use warpspec_sema::{
    IntegerPolicy,
    cfg::{parse_file, parse_source},
};

#[test]
fn source_and_file_validate_the_same_tables_and_numerals() {
    let name = format!("warpspec-{}.cfg", std::process::id());
    let path = std::env::temp_dir().join(&name);
    for (src, tlc, valid) in [
        ("INIT Init\nNEXT Next\nCONSTANT F(1) = 2", true, true),
        ("CONSTANT F(1) = 2 F(1,2) = 3", false, false),
        ("CONSTANT F = 1 F(2) = 3", true, false),
        ("CONSTANT N = 2147483648", true, false),
        ("CONSTANT N = 2147483648", false, true),
        ("CONSTANT N = 9223372036854775808", false, false),
        ("INIT", false, false),
    ] {
        std::fs::write(&path, src).unwrap();
        let disk = parse_file(&path, IntegerPolicy::from_tlc_flag(tlc));
        std::fs::remove_file(&path).unwrap();
        let memory = parse_source(&name, src, tlc);
        assert_eq!(memory.is_ok(), valid, "{src}");
        assert_eq!(
            memory.as_ref().map(|p| p.raw()),
            disk.as_ref().map(|p| p.raw())
        );
    }
}
