// A certificate may read `kernel::block`, `kernel::schedule` and `kernel::env`, and may not name a
// rule: the two backends must not share a bug it would take two reviews to find.
fn main() {
    let _ = kernel::rules::check;
}
