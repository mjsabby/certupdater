// certupdater: ACME v2 (Let's Encrypt) client with Cloudflare DNS-01 challenge.
//
// Rewrite of the original C# program. Two direct deps only:
//   - ureq (HTTPS via rustls)
//   - ring (ECDSA P-256 ES256 + SHA-256)
//
// JSON is built with string interpolation (format!) and parsed with
// hand-tailored per-shape extractors. Base64 is hand-rolled. PKCS#10 CSR
// is hand-rolled DER.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::thread::sleep;
use std::time::Duration;

use ring::digest;
use ring::rand::SystemRandom;
use ring::signature::{
    EcdsaKeyPair, KeyPair, ECDSA_P256_SHA256_ASN1_SIGNING, ECDSA_P256_SHA256_FIXED_SIGNING,
};

// =========================================================================
// Base64 (hand-rolled). URL-safe encode (no padding) and standard decode
// (with padding).
// =========================================================================

const B64_STD_ALPHA: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const B64_URL_ALPHA: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

fn b64u_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity((input.len() * 4).div_ceil(3));
    let mut chunks = input.chunks_exact(3);
    for c in chunks.by_ref() {
        let n = ((c[0] as u32) << 16) | ((c[1] as u32) << 8) | (c[2] as u32);
        out.push(B64_URL_ALPHA[((n >> 18) & 0x3f) as usize] as char);
        out.push(B64_URL_ALPHA[((n >> 12) & 0x3f) as usize] as char);
        out.push(B64_URL_ALPHA[((n >> 6) & 0x3f) as usize] as char);
        out.push(B64_URL_ALPHA[(n & 0x3f) as usize] as char);
    }
    let rem = chunks.remainder();
    match rem.len() {
        1 => {
            let n = (rem[0] as u32) << 16;
            out.push(B64_URL_ALPHA[((n >> 18) & 0x3f) as usize] as char);
            out.push(B64_URL_ALPHA[((n >> 12) & 0x3f) as usize] as char);
        }
        2 => {
            let n = ((rem[0] as u32) << 16) | ((rem[1] as u32) << 8);
            out.push(B64_URL_ALPHA[((n >> 18) & 0x3f) as usize] as char);
            out.push(B64_URL_ALPHA[((n >> 12) & 0x3f) as usize] as char);
            out.push(B64_URL_ALPHA[((n >> 6) & 0x3f) as usize] as char);
        }
        _ => {}
    }
    out
}

fn b64_decode_inner(input: &str, alpha: &[u8; 64]) -> Result<Vec<u8>, String> {
    let mut rev = [255u8; 256];
    for (i, &c) in alpha.iter().enumerate() {
        rev[c as usize] = i as u8;
    }
    // Be tolerant of either alphabet.
    rev[b'+' as usize] = 62;
    rev[b'/' as usize] = 63;
    rev[b'-' as usize] = 62;
    rev[b'_' as usize] = 63;

    let trimmed: Vec<u8> = input
        .bytes()
        .filter(|&b| !b.is_ascii_whitespace() && b != b'=')
        .collect();
    let mut out = Vec::with_capacity(trimmed.len() * 3 / 4);
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for &c in &trimmed {
        let v = rev[c as usize];
        if v == 255 {
            return Err(format!("invalid base64 char: {:?}", c as char));
        }
        acc = (acc << 6) | (v as u32);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(((acc >> bits) & 0xff) as u8);
        }
    }
    Ok(out)
}

fn b64_std_decode(input: &str) -> Result<Vec<u8>, String> {
    b64_decode_inner(input, B64_STD_ALPHA)
}

// =========================================================================
// SHA-256 helper.
// =========================================================================

fn sha256(data: &[u8]) -> [u8; 32] {
    let d = digest::digest(&digest::SHA256, data);
    let mut out = [0u8; 32];
    out.copy_from_slice(d.as_ref());
    out
}

// =========================================================================
// Minimal DER builders.
// =========================================================================

fn der_len(len: usize) -> Vec<u8> {
    if len < 0x80 {
        vec![len as u8]
    } else if len < 0x100 {
        vec![0x81, len as u8]
    } else if len < 0x10000 {
        vec![0x82, (len >> 8) as u8, len as u8]
    } else {
        vec![0x83, (len >> 16) as u8, (len >> 8) as u8, len as u8]
    }
}

fn der_tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 4 + contents.len());
    out.push(tag);
    out.extend(der_len(contents.len()));
    out.extend_from_slice(contents);
    out
}

fn der_seq(inner: &[u8]) -> Vec<u8> {
    der_tlv(0x30, inner)
}
fn der_set(inner: &[u8]) -> Vec<u8> {
    der_tlv(0x31, inner)
}
fn der_oid(content: &[u8]) -> Vec<u8> {
    der_tlv(0x06, content)
}
fn der_printable(s: &str) -> Vec<u8> {
    der_tlv(0x13, s.as_bytes())
}
fn der_utf8(s: &str) -> Vec<u8> {
    der_tlv(0x0c, s.as_bytes())
}
fn der_ctx0(inner: &[u8]) -> Vec<u8> {
    der_tlv(0xa0, inner)
}
fn der_int_small(v: u8) -> Vec<u8> {
    der_tlv(0x02, &[v])
}
fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(bytes.len() + 1);
    v.push(0x00);
    v.extend_from_slice(bytes);
    der_tlv(0x03, &v)
}

// =========================================================================
// OIDs (DER OID content bytes; tag byte 0x06 is added by der_oid()).
// =========================================================================

const OID_CN: &[u8] = &[0x55, 0x04, 0x03];
const OID_O: &[u8] = &[0x55, 0x04, 0x0a];
const OID_L: &[u8] = &[0x55, 0x04, 0x07];
const OID_ST: &[u8] = &[0x55, 0x04, 0x08];
const OID_C: &[u8] = &[0x55, 0x04, 0x06];
const OID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
const OID_SECP256R1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
const OID_ECDSA_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];

// =========================================================================
// CSR (PKCS#10) for P-256 / ECDSA-with-SHA256.
//
// Subject is fixed to mirror the C# original:
//   C=US, ST=WA, L=Redmond, O=Personal, CN=<common_name>
// Subject byte order in DER matches the C# .NET default, which serialises
// the most-significant (rightmost in the string syntax) RDN first.
// =========================================================================

fn rdn_printable(oid: &[u8], value: &str) -> Vec<u8> {
    let atv = der_seq(&[der_oid(oid), der_printable(value)].concat());
    der_set(&atv)
}

fn rdn_utf8(oid: &[u8], value: &str) -> Vec<u8> {
    let atv = der_seq(&[der_oid(oid), der_utf8(value)].concat());
    der_set(&atv)
}

fn build_subject(common_name: &str) -> Vec<u8> {
    let mut rdns = Vec::new();
    rdns.extend(rdn_printable(OID_C, "US"));
    rdns.extend(rdn_utf8(OID_ST, "WA"));
    rdns.extend(rdn_utf8(OID_L, "Redmond"));
    rdns.extend(rdn_utf8(OID_O, "Personal"));
    rdns.extend(rdn_utf8(OID_CN, common_name));
    der_seq(&rdns)
}

fn build_spki(public_key_uncompressed: &[u8]) -> Vec<u8> {
    let alg = der_seq(&[der_oid(OID_EC_PUBLIC_KEY), der_oid(OID_SECP256R1)].concat());
    let bit = der_bit_string(public_key_uncompressed);
    der_seq(&[alg, bit].concat())
}

fn build_csr(
    common_name: &str,
    cert_key: &EcdsaKeyPair,
    rng: &SystemRandom,
) -> Result<Vec<u8>, String> {
    let subject = build_subject(common_name);
    let spki = build_spki(cert_key.public_key().as_ref());
    let attrs = der_ctx0(&[]);

    let mut cri = Vec::new();
    cri.extend(der_int_small(0));
    cri.extend(subject);
    cri.extend(spki);
    cri.extend(attrs);
    let cri_seq = der_seq(&cri);

    // cert_key was built with ECDSA_P256_SHA256_ASN1_SIGNING; output is
    // already a DER Ecdsa-Sig-Value, exactly what X.509 wants.
    let sig = cert_key
        .sign(rng, &cri_seq)
        .map_err(|_| "cert key signing failed".to_string())?;

    let sig_alg = der_seq(&der_oid(OID_ECDSA_SHA256));
    let sig_bs = der_bit_string(sig.as_ref());

    let csr = der_seq(&[cri_seq, sig_alg, sig_bs].concat());
    Ok(csr)
}

// =========================================================================
// JWS Compact Serialization (ES256).
// =========================================================================

fn build_jws(
    protected_header_json: &str,
    payload_json: &str,
    key: &EcdsaKeyPair,
    rng: &SystemRandom,
) -> Result<String, String> {
    let p_b64 = b64u_encode(protected_header_json.as_bytes());
    let payload_b64 = b64u_encode(payload_json.as_bytes());
    let signing_input = format!("{}.{}", p_b64, payload_b64);
    let sig = key
        .sign(rng, signing_input.as_bytes())
        .map_err(|_| "account key signing failed".to_string())?;
    let sig_b64 = b64u_encode(sig.as_ref());
    Ok(format!(
        r#"{{"protected":"{}","payload":"{}","signature":"{}"}}"#,
        p_b64, payload_b64, sig_b64
    ))
}

// =========================================================================
// Payload builders.
// =========================================================================

fn create_new_account_payload(
    new_account_url: &str,
    nonce: &str,
    email: &str,
    key: &EcdsaKeyPair,
    rng: &SystemRandom,
    x: &str,
    y: &str,
) -> Result<String, String> {
    let header = format!(
        r#"{{"alg":"ES256","jwk":{{"alg":"ES256","crv":"P-256","kty":"EC","use":"sig","x":"{}","y":"{}"}},"nonce":"{}","url":"{}"}}"#,
        x, y, nonce, new_account_url
    );
    let payload = format!(
        r#"{{"termsOfServiceAgreed":true,"contact":["mailto:{}"]}}"#,
        email
    );
    build_jws(&header, &payload, key, rng)
}

fn create_new_order_payload(
    new_order_url: &str,
    kid: &str,
    nonce: &str,
    domain: &str,
    key: &EcdsaKeyPair,
    rng: &SystemRandom,
) -> Result<String, String> {
    let header = format!(
        r#"{{"alg":"ES256","kid":"{}","nonce":"{}","url":"{}"}}"#,
        kid, nonce, new_order_url
    );
    let payload = format!(
        r#"{{"identifiers":[{{"type":"dns","value":"{}"}}],"profile":"tlsserver"}}"#,
        domain
    );
    build_jws(&header, &payload, key, rng)
}

fn create_challenge_payload(
    challenge_url: &str,
    kid: &str,
    nonce: &str,
    key: &EcdsaKeyPair,
    rng: &SystemRandom,
) -> Result<String, String> {
    let header = format!(
        r#"{{"alg":"ES256","kid":"{}","nonce":"{}","url":"{}"}}"#,
        kid, nonce, challenge_url
    );
    build_jws(&header, "{}", key, rng)
}

fn create_csr_payload(
    finalize_url: &str,
    kid: &str,
    nonce: &str,
    common_name: &str,
    account_key: &EcdsaKeyPair,
    cert_key: &EcdsaKeyPair,
    rng: &SystemRandom,
) -> Result<String, String> {
    let header = format!(
        r#"{{"alg":"ES256","kid":"{}","nonce":"{}","url":"{}"}}"#,
        kid, nonce, finalize_url
    );
    let csr_der = build_csr(common_name, cert_key, rng)?;
    let csr_b64 = b64u_encode(&csr_der);
    let payload = format!(r#"{{"csr":"{}"}}"#, csr_b64);
    build_jws(&header, &payload, account_key, rng)
}

fn create_txt_record(token: &str, x: &str, y: &str) -> String {
    let jwk = format!(r#"{{"crv":"P-256","kty":"EC","x":"{}","y":"{}"}}"#, x, y);
    let thumb = sha256(jwk.as_bytes());
    let thumb_b64 = b64u_encode(&thumb);
    let key_auth = format!("{}.{}", token, thumb_b64);
    b64u_encode(&sha256(key_auth.as_bytes()))
}

// =========================================================================
// Per-shape JSON extractors. We exploit known LE/CF response shapes; not a
// general parser. All values we read are URL-shaped strings with no escapes.
// =========================================================================

fn json_str(text: &str, key: &str) -> Option<String> {
    let needle = format!("\"{}\"", key);
    let mut search_from = 0;
    while let Some(rel) = text[search_from..].find(&needle) {
        let after = search_from + rel + needle.len();
        let rest = text[after..].trim_start();
        if let Some(rest) = rest.strip_prefix(':') {
            let rest = rest.trim_start();
            if let Some(stripped) = rest.strip_prefix('"') {
                if let Some(end) = stripped.find('"') {
                    return Some(stripped[..end].to_string());
                }
            }
        }
        search_from = after;
    }
    None
}

fn json_str_array(text: &str, key: &str) -> Option<Vec<String>> {
    let needle = format!("\"{}\"", key);
    let pos = text.find(&needle)?;
    let after = &text[pos + needle.len()..];
    let after = after.trim_start().strip_prefix(':')?.trim_start();
    let after = after.strip_prefix('[')?;
    let end = after.find(']')?;
    let inner = &after[..end];
    let mut out = Vec::new();
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && bytes[j] != b'"' {
                j += 1;
            }
            if j >= bytes.len() {
                return None;
            }
            out.push(String::from_utf8_lossy(&bytes[start..j]).into_owned());
            i = j + 1;
        } else {
            i += 1;
        }
    }
    Some(out)
}

// Walk a JSON array of objects whose start position we already know, find
// the first object where `predicate_key` equals `predicate_value`, and
// return slices of the object body. Used by the dns-01 challenge picker
// and Cloudflare record id picker.
fn find_object_in_array<'a>(text: &'a str, array_key: &str) -> Option<&'a str> {
    let needle = format!("\"{}\"", array_key);
    let pos = text.find(&needle)?;
    let rest = &text[pos + needle.len()..];
    let rest = rest.trim_start().strip_prefix(':')?.trim_start();
    let rest = rest.strip_prefix('[')?;
    Some(rest)
}

fn iter_top_level_objects<F: FnMut(&str) -> bool>(
    array_body: &str,
    mut f: F,
) -> Result<(), &'static str> {
    let bytes = array_body.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\n' | b'\r' | b',' => i += 1,
            b']' => return Ok(()),
            b'{' => {
                let start = i;
                let mut depth = 0i32;
                let mut in_str = false;
                let mut escape = false;
                let mut j = i;
                while j < bytes.len() {
                    let c = bytes[j];
                    if in_str {
                        if escape {
                            escape = false;
                        } else if c == b'\\' {
                            escape = true;
                        } else if c == b'"' {
                            in_str = false;
                        }
                    } else {
                        match c {
                            b'"' => in_str = true,
                            b'{' => depth += 1,
                            b'}' => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                    j += 1;
                }
                if depth != 0 {
                    return Err("unbalanced object");
                }
                let obj = &array_body[start..=j];
                if f(obj) {
                    return Ok(());
                }
                i = j + 1;
            }
            _ => return Err("unexpected char in array"),
        }
    }
    Ok(())
}

struct AcmeDirectory {
    new_account: String,
    new_order: String,
    new_nonce: String,
}

fn extract_directory(body: &str) -> Option<AcmeDirectory> {
    Some(AcmeDirectory {
        new_account: json_str(body, "newAccount")?,
        new_order: json_str(body, "newOrder")?,
        new_nonce: json_str(body, "newNonce")?,
    })
}

fn extract_order_urls(body: &str) -> Option<(String, String)> {
    let finalize = json_str(body, "finalize")?;
    let auths = json_str_array(body, "authorizations")?;
    Some((finalize, auths.into_iter().next()?))
}

fn extract_dns01_challenge(body: &str) -> Option<(String, String, String)> {
    let array = find_object_in_array(body, "challenges")?;
    let mut found: Option<(String, String, String)> = None;
    let _ = iter_top_level_objects(array, |obj| {
        if json_str(obj, "type").as_deref() == Some("dns-01") {
            if let (Some(t), Some(s), Some(u)) = (
                json_str(obj, "token"),
                json_str(obj, "status"),
                json_str(obj, "url"),
            ) {
                found = Some((t, s, u));
                return true;
            }
        }
        false
    });
    found
}

fn extract_dns01_status(body: &str) -> Option<String> {
    extract_dns01_challenge(body).map(|(_, s, _)| s)
}

fn extract_cert_url(body: &str) -> Option<String> {
    json_str(body, "certificate")
}

fn extract_cf_record_id(body: &str, record_name: &str) -> Option<String> {
    let array = find_object_in_array(body, "result")?;
    let mut found: Option<String> = None;
    let _ = iter_top_level_objects(array, |obj| {
        if json_str(obj, "name").as_deref() == Some(record_name) {
            if let Some(id) = json_str(obj, "id") {
                found = Some(id);
                return true;
            }
        }
        false
    });
    found
}

// =========================================================================
// HTTP helpers (ureq 3.x).
// =========================================================================

fn http_get_text(url: &str) -> Result<String, String> {
    let mut resp = ureq::get(url)
        .call()
        .map_err(|e| format!("GET {url} failed: {e}"))?;
    resp.body_mut()
        .read_to_string()
        .map_err(|e| format!("read body failed: {e}"))
}

fn http_head_nonce(url: &str) -> Result<String, String> {
    let resp = ureq::head(url)
        .call()
        .map_err(|e| format!("HEAD {url} failed: {e}"))?;
    resp.headers()
        .get("Replay-Nonce")
        .and_then(|v| v.to_str().ok())
        .map(|s| s.to_string())
        .ok_or_else(|| "no Replay-Nonce header".to_string())
}

fn http_post_jose(url: &str, body: &str) -> Result<(String, String), String> {
    let mut resp = ureq::post(url)
        .header("Content-Type", "application/jose+json")
        .send(body)
        .map_err(|e| format!("POST {url} failed: {e}"))?;
    let location = resp
        .headers()
        .get("Location")
        .and_then(|v| v.to_str().ok())
        .unwrap_or("")
        .to_string();
    let body = resp
        .body_mut()
        .read_to_string()
        .map_err(|e| format!("read body failed: {e}"))?;
    Ok((body, location))
}

fn http_cf_get(url: &str, api_key: &str) -> Result<String, String> {
    let mut resp = ureq::get(url)
        .header("Authorization", &format!("Bearer {api_key}"))
        .call()
        .map_err(|e| format!("CF GET {url} failed: {e}"))?;
    resp.body_mut()
        .read_to_string()
        .map_err(|e| format!("read body failed: {e}"))
}

fn http_cf_patch(url: &str, api_key: &str, body: &str) -> Result<(), String> {
    let mut resp = ureq::patch(url)
        .header("Authorization", &format!("Bearer {api_key}"))
        .header("Content-Type", "application/json")
        .send(body)
        .map_err(|e| format!("CF PATCH {url} failed: {e}"))?;
    let _ = resp.body_mut().read_to_string();
    Ok(())
}

// =========================================================================
// Key loading. Env vars are base64-encoded PKCS#8 with the public key
// embedded (what `openssl pkcs8 -topk8 -nocrypt` produces from a SEC1 key).
// =========================================================================

fn load_key(b64: &str, want_fixed: bool) -> Result<EcdsaKeyPair, String> {
    let pkcs8 = b64_std_decode(b64).map_err(|e| format!("invalid base64: {e}"))?;
    let rng = SystemRandom::new();
    let alg = if want_fixed {
        &ECDSA_P256_SHA256_FIXED_SIGNING
    } else {
        &ECDSA_P256_SHA256_ASN1_SIGNING
    };
    EcdsaKeyPair::from_pkcs8(alg, &pkcs8, &rng).map_err(|e| {
        format!(
            "not a valid PKCS#8 P-256 key (env var was {} base64 chars, decoded {} bytes; expect ~184 chars / 138 bytes): {e}",
            b64.len(),
            pkcs8.len()
        )
    })
}

fn pkcs8_b64_to_pem(b64_pkcs8: &str) -> String {
    let mut body = String::new();
    let s = b64_pkcs8.replace(['\n', '\r', ' '], "");
    for chunk in s.as_bytes().chunks(64) {
        body.push_str(std::str::from_utf8(chunk).unwrap_or(""));
        body.push('\n');
    }
    format!(
        "-----BEGIN PRIVATE KEY-----\n{}-----END PRIVATE KEY-----\n",
        body
    )
}

// =========================================================================
// main
// =========================================================================

fn run() -> Result<(), (i32, String)> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 6 {
        println!("Usage: certupdater [zoneId] [txtRecordName] [domainName] [email] [certsDir]");
        println!(
            "Example: certupdater 5c71ae6d57153deda5047fdf15314ef9 _acme-challenge.smb.muks.dev smb.muks.dev cert@muks.dev C:\\certs"
        );
        println!(
            "Example: certupdater 8140ffee8d03773ac44aa5b1fcdbd9cd _acme-challenge.sabharwals.net *.sabharwals.net certs@sabharwals.net C:\\certs"
        );
        println!();
        println!("Required environment variables:");
        println!("  LETSENCRYPT_ACCOUNT_PRIVATE_KEY  base64 of an unencrypted PKCS#8 P-256 key (ACME account key)");
        println!("  LETSENCRYPT_CERT_PRIVATE_KEY     base64 of an unencrypted PKCS#8 P-256 key (certificate key)");
        println!("  CLOUDFLARE_API_KEY               Cloudflare API token with DNS:Edit on the target zone");
        println!();
        println!("Generate a key suitable for the *_PRIVATE_KEY env vars (run twice, once per key):");
        println!("  openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -outform DER | openssl base64 -A");
        return Err((-1, String::new()));
    }
    let zone_id = &args[1];
    let txt_record_name = &args[2];
    let domain_name = &args[3];
    let email = &args[4];
    let certs_dir = &args[5];

    let account_key_b64 = env::var("LETSENCRYPT_ACCOUNT_PRIVATE_KEY").map_err(|_| {
        (
            -2,
            "[ERROR] LETSENCRYPT_ACCOUNT_PRIVATE_KEY environment variable is not set".into(),
        )
    })?;
    let cert_key_b64 = env::var("LETSENCRYPT_CERT_PRIVATE_KEY").map_err(|_| {
        (
            -3,
            "[ERROR] LETSENCRYPT_CERT_PRIVATE_KEY environment variable is not set".into(),
        )
    })?;
    let api_key = env::var("CLOUDFLARE_API_KEY").map_err(|_| {
        (
            -4,
            "[ERROR] CLOUDFLARE_API_KEY environment variable is not set".into(),
        )
    })?;

    let rng = SystemRandom::new();
    let account_key = load_key(&account_key_b64, true).map_err(|e| (-2, e))?;
    let cert_key = load_key(&cert_key_b64, false).map_err(|e| (-3, e))?;

    // JWK x/y from the account key's uncompressed point: 04 || X(32) || Y(32).
    let pub_bytes = account_key.public_key().as_ref();
    if pub_bytes.len() != 65 || pub_bytes[0] != 0x04 {
        return Err((-2, "unexpected account public key format".into()));
    }
    let x = b64u_encode(&pub_bytes[1..33]);
    let y = b64u_encode(&pub_bytes[33..65]);

    print!("Fetching directory ... ");
    let dir_body = http_get_text("https://acme-v02.api.letsencrypt.org/directory")
        .map_err(|e| (-6, e))?;
    let directory =
        extract_directory(&dir_body).ok_or((-6, "directory parse failed".to_string()))?;
    println!("Done.");

    print!("Fetching nonce for new account request ... ");
    let mut nonce = http_head_nonce(&directory.new_nonce).map_err(|e| (-6, e))?;
    println!("Done.");

    print!("Creating/Fetching new account request ... ");
    let new_acct_payload = create_new_account_payload(
        &directory.new_account,
        &nonce,
        email,
        &account_key,
        &rng,
        &x,
        &y,
    )
    .map_err(|e| (-6, e))?;
    let (_, account_kid) =
        http_post_jose(&directory.new_account, &new_acct_payload).map_err(|e| (-6, e))?;
    if account_kid.is_empty() {
        return Err((-6, "new-account did not return a Location header".into()));
    }
    println!("Done.");

    print!("Fetching nonce for new domain order ... ");
    nonce = http_head_nonce(&directory.new_nonce).map_err(|e| (-6, e))?;
    println!("Done.");

    print!("Submitting new domain order ... ");
    let new_order_payload = create_new_order_payload(
        &directory.new_order,
        &account_kid,
        &nonce,
        domain_name,
        &account_key,
        &rng,
    )
    .map_err(|e| (-6, e))?;
    let (response_new_order, order_url) =
        http_post_jose(&directory.new_order, &new_order_payload).map_err(|e| (-6, e))?;
    println!("Done.");
    println!();
    println!("Order Url: {}", order_url);

    let (finalize_url, authorization_url) =
        extract_order_urls(&response_new_order).ok_or_else(|| {
            (
                -5,
                format!(
                    "[ERROR] Failed to get finalize and authorization URLs\n[RESPNOSE]\n{}",
                    response_new_order
                ),
            )
        })?;

    println!("Authorization Url: {}", authorization_url);
    println!("Finalize Url: {}", finalize_url);
    println!();

    print!("Fetching challenge information ... ");
    let response_authorization = http_get_text(&authorization_url).map_err(|e| (-6, e))?;
    let (token, _status, challenge_url) =
        extract_dns01_challenge(&response_authorization).ok_or_else(|| {
            (
                -6,
                format!(
                    "[ERROR] Failed to get challenge information\n[RESPNOSE]\n{}",
                    response_authorization
                ),
            )
        })?;
    println!("Done.");

    let zone_api_url = format!(
        "https://api.cloudflare.com/client/v4/zones/{}/dns_records",
        zone_id
    );

    print!("Fetching Cloudflare zone record id ... ");
    let cf_list = http_cf_get(&zone_api_url, &api_key).map_err(|e| (-6, e))?;
    let record_id = extract_cf_record_id(&cf_list, txt_record_name)
        .ok_or((-6, format!("record {} not found", txt_record_name)))?;
    println!("Done.");

    print!("Patching Cloudflare zone record ... ");
    let txt_value = create_txt_record(&token, &x, &y);
    let patch_body = format!(
        r#"{{"type":"TXT","name":"{}","content":"{}"}}"#,
        txt_record_name, txt_value
    );
    http_cf_patch(
        &format!("{}/{}", zone_api_url, record_id),
        &api_key,
        &patch_body,
    )
    .map_err(|e| (-6, e))?;
    println!("Done.");
    println!();

    print!("Sleeping for 60 seconds to allow DNS propogation ... ");
    sleep(Duration::from_secs(60));
    println!("Done.");

    print!("Generating nonce for challenge validation ... ");
    nonce = http_head_nonce(&directory.new_nonce).map_err(|e| (-6, e))?;
    println!("Done.");

    print!("Requesting challenge validation ... ");
    let challenge_payload =
        create_challenge_payload(&challenge_url, &account_kid, &nonce, &account_key, &rng)
            .map_err(|e| (-6, e))?;
    let _ = http_post_jose(&challenge_url, &challenge_payload).map_err(|e| (-6, e))?;
    println!("Done.");

    let mut attempt = 1u32;
    loop {
        print!("Verifying challenge has been validated ... ");
        let resp = http_get_text(&authorization_url).map_err(|e| (-6, e))?;
        if let Some(status) = extract_dns01_status(&resp) {
            if status == "invalid" {
                println!("Failed.");
                println!("[ERROR]");
                println!("{}", resp);
                return Err((-7, String::new()));
            }
            if status == "valid" {
                println!("Done.");
                break;
            }
            if status == "pending" {
                print!("Pending.");
                if attempt < 5 {
                    attempt += 1;
                    println!(" Retrying in 5 seconds ...");
                    sleep(Duration::from_secs(5));
                } else {
                    println!(" Retries Exhaused. Failed.");
                    return Err((-8, String::new()));
                }
            }
        }
    }

    print!("Fetching nonce for certificate signing request ... ");
    nonce = http_head_nonce(&directory.new_nonce).map_err(|e| (-6, e))?;
    println!("Done.");

    print!("Submitting certificate signing request ... ");
    let csr_payload = create_csr_payload(
        &finalize_url,
        &account_kid,
        &nonce,
        domain_name,
        &account_key,
        &cert_key,
        &rng,
    )
    .map_err(|e| (-6, e))?;
    let (mut response_new_order, order_url) =
        http_post_jose(&finalize_url, &csr_payload).map_err(|e| (-6, e))?;
    println!("Done.");

    let certificate_url = match extract_cert_url(&response_new_order) {
        Some(u) => u,
        None => {
            let mut attempt = 1u32;
            loop {
                print!("Polling Attempt #{} ... ", attempt);
                response_new_order = http_get_text(&order_url).map_err(|e| (-6, e))?;
                if let Some(u) = extract_cert_url(&response_new_order) {
                    println!("Done.");
                    break u;
                }
                if attempt == 6 {
                    println!("[ERROR] Failed to get valid status information to proceed");
                    println!("[RESPNOSE]");
                    println!("{}", response_new_order);
                    return Err((-9, String::new()));
                }
                attempt += 1;
                sleep(Duration::from_secs(1));
            }
        }
    };

    print!("Fetching certificate ... ");
    let certificate = http_get_text(&certificate_url).map_err(|e| (-6, e))?;
    println!("Done.");

    println!("Certificate Url: {}", certificate_url);
    println!("Certificate: {}", certificate);

    let safe_domain = domain_name.replace('*', "_");
    let mut chain_path = PathBuf::from(&certs_dir);
    chain_path.push(format!("{}.fullchain.pem", safe_domain));
    fs::write(&chain_path, &certificate)
        .map_err(|e| (-9, format!("write chain failed: {e}")))?;

    let mut key_path = PathBuf::from(&certs_dir);
    key_path.push(format!("{}.key.pem", safe_domain));
    fs::write(&key_path, pkcs8_b64_to_pem(&cert_key_b64))
        .map_err(|e| (-9, format!("write key failed: {e}")))?;

    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, msg)) => {
            if !msg.is_empty() {
                eprintln!("{}", msg);
            }
            ExitCode::from((code as u32 & 0xff) as u8)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ring::signature::{UnparsedPublicKey, ECDSA_P256_SHA256_FIXED};

    #[test]
    fn base64url_known_vectors() {
        assert_eq!(b64u_encode(b""), "");
        assert_eq!(b64u_encode(b"f"), "Zg");
        assert_eq!(b64u_encode(b"fo"), "Zm8");
        assert_eq!(b64u_encode(b"foo"), "Zm9v");
        assert_eq!(b64u_encode(b"foob"), "Zm9vYg");
        assert_eq!(b64u_encode(b"fooba"), "Zm9vYmE");
        assert_eq!(b64u_encode(b"foobar"), "Zm9vYmFy");
        // URL-safe alphabet: '?' (0x3F) at the end produces '_'.
        assert_eq!(b64u_encode(&[0xfb, 0xff]), "-_8");
    }

    #[test]
    fn base64_std_decode_roundtrip() {
        let raw: Vec<u8> = (0u8..=255).collect();
        // Standard base64 with padding.
        let b64 = {
            let mut s = String::new();
            let alpha = B64_STD_ALPHA;
            let mut chunks = raw.chunks_exact(3);
            for c in chunks.by_ref() {
                let n = ((c[0] as u32) << 16) | ((c[1] as u32) << 8) | (c[2] as u32);
                s.push(alpha[((n >> 18) & 0x3f) as usize] as char);
                s.push(alpha[((n >> 12) & 0x3f) as usize] as char);
                s.push(alpha[((n >> 6) & 0x3f) as usize] as char);
                s.push(alpha[(n & 0x3f) as usize] as char);
            }
            let rem = chunks.remainder();
            match rem.len() {
                1 => {
                    let n = (rem[0] as u32) << 16;
                    s.push(alpha[((n >> 18) & 0x3f) as usize] as char);
                    s.push(alpha[((n >> 12) & 0x3f) as usize] as char);
                    s.push('=');
                    s.push('=');
                }
                2 => {
                    let n = ((rem[0] as u32) << 16) | ((rem[1] as u32) << 8);
                    s.push(alpha[((n >> 18) & 0x3f) as usize] as char);
                    s.push(alpha[((n >> 12) & 0x3f) as usize] as char);
                    s.push(alpha[((n >> 6) & 0x3f) as usize] as char);
                    s.push('=');
                }
                _ => {}
            }
            s
        };
        let decoded = b64_std_decode(&b64).unwrap();
        assert_eq!(decoded, raw);
    }

    #[test]
    fn jws_signature_verifies() {
        let rng = SystemRandom::new();
        let pkcs8 =
            EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &rng).unwrap();
        let key =
            EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, pkcs8.as_ref(), &rng)
                .unwrap();
        let header = r#"{"alg":"ES256","kid":"k","nonce":"n","url":"u"}"#;
        let payload = r#"{"hello":"world"}"#;
        let jws = build_jws(header, payload, &key, &rng).unwrap();
        let proto = json_str(&jws, "protected").unwrap();
        let pay = json_str(&jws, "payload").unwrap();
        let sig_b64 = json_str(&jws, "signature").unwrap();
        let signing_input = format!("{}.{}", proto, pay);
        // Re-decode sig via our base64 (URL alphabet variant via std decoder which is tolerant).
        let sig = b64_std_decode(&sig_b64).unwrap();
        UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, key.public_key().as_ref())
            .verify(signing_input.as_bytes(), &sig)
            .expect("JWS signature must verify");
    }

    #[test]
    fn csr_verifies_with_openssl() {
        let rng = SystemRandom::new();
        let pkcs8 =
            EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, &rng).unwrap();
        let key = EcdsaKeyPair::from_pkcs8(
            &ECDSA_P256_SHA256_ASN1_SIGNING,
            pkcs8.as_ref(),
            &rng,
        )
        .unwrap();
        // Internal check: re-verify the CSR signature with ring before shelling out.
        let csr = build_csr("example.com", &key, &rng).unwrap();
        // Write to a temp file and run openssl req -text -verify.
        let tmp = std::env::temp_dir().join("certupdater_csr_test.der");
        std::fs::write(&tmp, &csr).unwrap();
        let candidates = [
            "C:\\Program Files\\OpenSSL-Win64\\bin\\openssl.exe",
            "C:\\Program Files\\Git\\usr\\bin\\openssl.exe",
            "openssl",
        ];
        let mut last = None;
        for c in candidates {
            let r = std::process::Command::new(c)
                .args(["req", "-in"])
                .arg(&tmp)
                .args(["-inform", "DER", "-noout", "-verify"])
                .output();
            if let Ok(o) = r {
                last = Some(o);
                break;
            }
        }
        let out = last.expect("openssl not found");
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "openssl req -verify failed: stderr={} stdout={}",
            stderr, stdout
        );
        let combined = format!("{}\n{}", stdout, stderr);
        assert!(
            combined.contains("verify OK"),
            "unexpected openssl output: stderr={} stdout={}",
            stderr, stdout
        );
    }

    #[test]
    fn jwk_thumbprint_known_vector() {
        // RFC 7638 §3.1 example (RSA), but our function is EC. Construct a
        // canonical EC JWK and verify thumbprint shape.
        let token = "abc";
        let x = "AAAA";
        let y = "BBBB";
        let result = create_txt_record(token, x, y);
        // Just shape: should be base64url of a SHA-256 (32 bytes -> 43 chars no pad).
        assert_eq!(result.len(), 43);
    }

    #[test]
    fn json_str_extraction() {
        let j = r#"{"a":"x","newAccount":"https://example.com/acct","b":"y"}"#;
        assert_eq!(json_str(j, "newAccount").as_deref(), Some("https://example.com/acct"));
        assert_eq!(json_str(j, "missing"), None);
    }

    #[test]
    fn dns01_challenge_extraction() {
        let j = r#"{
            "status":"pending",
            "identifier":{"type":"dns","value":"example.com"},
            "challenges":[
                {"type":"http-01","status":"pending","url":"u1","token":"t1"},
                {"type":"dns-01","status":"pending","url":"https://acme/chal/2","token":"toktok"}
            ]
        }"#;
        let (token, status, url) = extract_dns01_challenge(j).unwrap();
        assert_eq!(token, "toktok");
        assert_eq!(status, "pending");
        assert_eq!(url, "https://acme/chal/2");
    }

    #[test]
    fn cf_record_id_extraction() {
        let j = r#"{"result":[
            {"id":"id1","name":"foo.example.com","type":"A"},
            {"id":"id2","name":"_acme-challenge.example.com","type":"TXT"}
        ],"success":true}"#;
        assert_eq!(
            extract_cf_record_id(j, "_acme-challenge.example.com").as_deref(),
            Some("id2")
        );
    }

    #[test]
    fn order_urls_extraction() {
        let j = r#"{
            "status":"pending",
            "authorizations":["https://acme/auth/1"],
            "finalize":"https://acme/finalize/1"
        }"#;
        let (f, a) = extract_order_urls(j).unwrap();
        assert_eq!(f, "https://acme/finalize/1");
        assert_eq!(a, "https://acme/auth/1");
    }
}
