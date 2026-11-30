//! The pins: `kernel::rules` is reached by the replay alone, so a certificate cannot name it.

#[test]
fn a_certificate_cannot_name_the_kernel_rules() {
    let cases = trybuild::TestCases::new();
    cases.compile_fail("tests/ui/rules.rs");
}
