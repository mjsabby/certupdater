// Embed an asInvoker manifest so the MSVC linker doesn't auto-elevate the
// binary based on its file name (Windows treats names containing "setup",
// "install", "update", "patch" as legacy installer executables and
// silently triggers UAC).
fn main() {
    println!("cargo:rerun-if-changed=app.manifest");
    if std::env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("msvc") {
        println!("cargo:rustc-link-arg-bins=/MANIFEST:EMBED");
        println!("cargo:rustc-link-arg-bins=/MANIFESTINPUT:app.manifest");
    }
}
