//! The olean cache, `<pin>/.lake/ledger-cache`: one entry per module, keyed by its source, the modules
//! it imports, and the pin's identity. Nothing evicts it — an entry is 1 KB to 1.3 MB, `std/`'s 38
//! modules take 9.5 MB — and it sits in the pin's gitignored build area, which re-provisioning drops.

use std::path::{Path, PathBuf};

use crate::Failure;

use super::{ARTEFACTS, Pins, canonical};

/// The cache directory of a pin: beside the `.lake` build the pin's own oleans come from.
pub(crate) fn directory(pin: &Path) -> PathBuf {
    pin.join(".lake/ledger-cache")
}

/// What a key names: the toolchain, the manifest, and by content the oleans the pin's own build and
/// the artefact tree `lean_root` adds supply. A Lake package beside the pin is named by its manifest
/// revision, not its oleans: Mathlib's 7 GiB and what it depends on move every key together.
pub(crate) fn identity(pins: &Pins, added: Option<&Path>) -> Result<String, Failure> {
    let mut fields = Fields::new();
    fields.push(RECIPE);
    fields.push(&pins.toolchain);
    fields.push(&pins.manifest);
    fields.push(&artefacts(&pins.directory.join(ARTEFACTS))?);
    fields.push(&match added {
        Some(tree) => artefacts(tree)?,
        None => String::new(),
    });
    Ok(fields.finish())
}

/// The content of every olean under a tree, which the identity names: an olean the pin or a
/// `--lean-root` supplies is imported by emitted modules and is not one, so no per-module key names
/// it, and a library rebuilt from other sources would otherwise hit an entry compiled against it.
fn artefacts(tree: &Path) -> Result<String, Failure> {
    let mut found = Vec::new();
    oleans(tree, &mut Vec::new(), &mut found)?;
    found.sort();
    let mut fields = Fields::new();
    for path in &found {
        let relative = path.strip_prefix(tree).unwrap_or(path).to_string_lossy();
        let bytes = std::fs::read(path)
            .map_err(|error| Failure::Unreadable(format!("{}: {error}", path.display())))?;
        fields.push(&relative);
        fields.bytes(&bytes);
    }
    Ok(fields.finish())
}

/// Every `.olean` under a directory, for `artefacts`. `visited` holds the directories already read by
/// their canonical path, so a tree that links to a directory it is under is read once.
fn oleans(
    directory: &Path,
    visited: &mut Vec<PathBuf>,
    found: &mut Vec<PathBuf>,
) -> Result<(), Failure> {
    let here = canonical(directory);
    if visited.contains(&here) {
        return Ok(());
    }
    visited.push(here);
    let read = |path: &Path, error: std::io::Error| {
        Failure::Unreadable(format!("{}: {error}", path.display()))
    };
    let entries = std::fs::read_dir(directory).map_err(|error| read(directory, error))?;
    for entry in entries {
        let entry = entry.map_err(|error| read(directory, error))?;
        let path = entry.path();
        let file = std::fs::metadata(&path).map_err(|error| read(&path, error))?;
        if file.is_dir() {
            oleans(&path, visited, found)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "olean")
        {
            found.push(path);
        }
    }
    Ok(())
}

/// The key of one module: the identity, the module's Lean name, its source bytes, and the keys of
/// the emitted modules it imports, in import order. An entry is reused exactly when compiling the
/// module again would write the same bytes.
pub(crate) fn key(identity: &str, name: &str, source: &[u8], imports: &[&str]) -> String {
    let mut fields = Fields::new();
    fields.push(identity);
    fields.push(name);
    fields.bytes(source);
    for import in imports {
        fields.push(import);
    }
    fields.finish()
}

/// The olean inside an entry directory, at the path `import` resolves the module name against:
/// `A.B.c` is `A/B/c.olean`, which is why an entry is a directory holding one olean.
pub(crate) fn olean(entry: &Path, name: &str) -> PathBuf {
    entry.join(name.replace('.', "/")).with_extension("olean")
}

/// The recipe a key was computed under, so a change to the fields below orphans the entries of the
/// recipe before it instead of reading them as one.
const RECIPE: &str = "ledger-certify-olean-1";

/// A framed digest: every field is written after its own length, so `("ab", "c")` and `("a", "bc")`
/// frame differently and one key never names two input lists.
struct Fields(Sha256);
impl Fields {
    fn new() -> Fields {
        Fields(Sha256::new())
    }

    fn push(&mut self, field: &str) {
        self.bytes(field.as_bytes());
    }

    fn bytes(&mut self, field: &[u8]) {
        self.0.write(&(field.len() as u64).to_le_bytes());
        self.0.write(field);
    }

    fn finish(self) -> String {
        self.0.hex()
    }
}

/// SHA-256, so a key cannot be forged: `std`'s `Hasher` is unspecified across releases, and a
/// non-cryptographic digest has collisions a `.ledger` source can be written to hit, either of
/// which reuses an olean that was never compiled from the module the key names.
struct Sha256 {
    state: [u32; 8],
    block: [u8; 64],
    used: usize,
    length: u64,
}

/// The first 32 bits of the fractional parts of the cube roots of the first 64 primes: SHA-256's
/// round constants as FIPS 180-4 publishes them.
const ROUNDS: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

impl Sha256 {
    fn new() -> Sha256 {
        Sha256 {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            block: [0; 64],
            used: 0,
            length: 0,
        }
    }

    fn write(&mut self, mut bytes: &[u8]) {
        self.length = self.length.wrapping_add(bytes.len() as u64);
        while !bytes.is_empty() {
            let take = (64 - self.used).min(bytes.len());
            self.block[self.used..self.used + take].copy_from_slice(&bytes[..take]);
            self.used += take;
            bytes = &bytes[take..];
            if self.used == 64 {
                let block = self.block;
                rounds(&mut self.state, &block);
                self.used = 0;
            }
        }
    }

    /// The digest, as FIPS 180-4 writes it: `0x80`, zeros up to the length field, and the message
    /// length in bits, big-endian, in the last eight bytes of the block.
    fn hex(mut self) -> String {
        let bits = self.length.wrapping_mul(8);
        self.write(&[0x80]);
        while self.used != 56 {
            self.write(&[0]);
        }
        self.write(&bits.to_be_bytes());
        let mut digest = String::with_capacity(64);
        for word in self.state {
            digest.push_str(&format!("{word:08x}"));
        }
        digest
    }
}

fn rounds(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut words = [0u32; 64];
    for (index, word) in block.chunks(4).enumerate() {
        words[index] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
    }
    for index in 16..64 {
        let x = words[index - 15];
        let y = words[index - 2];
        let small0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
        let small1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
        words[index] = words[index - 16]
            .wrapping_add(small0)
            .wrapping_add(words[index - 7])
            .wrapping_add(small1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for index in 0..64 {
        let big1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let choose = (e & f) ^ (!e & g);
        let first = h
            .wrapping_add(big1)
            .wrapping_add(choose)
            .wrapping_add(ROUNDS[index])
            .wrapping_add(words[index]);
        let big0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majority = (a & b) ^ (a & c) ^ (b & c);
        let second = big0.wrapping_add(majority);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(first);
        d = c;
        c = b;
        b = a;
        a = first.wrapping_add(second);
    }
    for (slot, value) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *slot = slot.wrapping_add(value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";
    const MATHLIB: &str = "56a005855ea17e0b0958f73ec801ae140b0a1679";

    /// The package Mathlib depends on, as the manifest pins it: a test varies it to hold Mathlib and
    /// move the dependency set.
    const BATTERIES: &str = "66e469188fe07963e5cf666c7d4433f45b8131c5";

    /// A manifest naming `mathlib` and `batteries`: the identity names the dependency set through the
    /// revisions the manifest lists.
    fn manifest(mathlib: &str, batteries: &str) -> String {
        format!(
            "{{\"packages\": [{{\"name\": \"mathlib\", \"rev\": \"{mathlib}\"}}, \
             {{\"name\": \"batteries\", \"rev\": \"{batteries}\"}}]}}"
        )
    }

    /// What a `key` frames, for the tests that vary only the module: a key is the digest of its fields,
    /// so a fixed one pins them without a pin directory.
    const IDENTITY: &str = "an identity";

    /// A pin directory whose build holds one olean, at a scratch path the caller removes.
    fn pin(name: &str, toolchain: &str, mathlib: &str) -> Pins {
        let directory = std::env::temp_dir().join(format!(
            "ledger-certify-cache-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(directory.join(ARTEFACTS)).expect("a build");
        std::fs::write(directory.join(ARTEFACTS).join("Test.olean"), b"olean").expect("an olean");
        Pins {
            directory,
            toolchain: toolchain.to_owned(),
            manifest: manifest(mathlib, BATTERIES),
            mathlib: mathlib.to_owned(),
            wanted: "4.35.0".to_owned(),
        }
    }

    fn identity(pins: &Pins, added: Option<&Path>) -> String {
        super::identity(pins, added).expect("an identity")
    }

    /// The digest is the published one, so a key computed here is the SHA-256 of its input list and
    /// not of some other function that happens to be deterministic.
    #[test]
    fn the_digest_is_sha_256() {
        for (message, published) in [
            (
                "",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                "abc",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
        ] {
            let mut digest = Sha256::new();
            digest.write(message.as_bytes());
            assert_eq!(digest.hex(), published, "{message:?}");
        }
    }

    #[test]
    fn one_input_list_is_one_key() {
        assert_eq!(
            key(IDENTITY, "std.set.mod", b"lemma A", &["aa", "bb"]),
            key(IDENTITY, "std.set.mod", b"lemma A", &["aa", "bb"])
        );
    }

    #[test]
    fn a_changed_source_changes_the_key() {
        assert_ne!(
            key(IDENTITY, "std.set.mod", b"lemma A", &[]),
            key(IDENTITY, "std.set.mod", b"lemma B", &[])
        );
    }

    /// Two modules of one source and one import list are two oleans: the name the key frames is what
    /// tells them apart.
    #[test]
    fn a_changed_name_changes_the_key() {
        assert_ne!(
            key(IDENTITY, "std.set.mod", b"lemma A", &[]),
            key(IDENTITY, "std.set.other", b"lemma A", &[])
        );
    }

    #[test]
    fn a_changed_import_changes_the_key() {
        assert_ne!(
            key(IDENTITY, "std.set.mod", b"lemma A", &["aa"]),
            key(IDENTITY, "std.set.mod", b"lemma A", &["bb"])
        );
        assert_ne!(
            key(IDENTITY, "std.set.mod", b"lemma A", &[]),
            key(IDENTITY, "std.set.mod", b"lemma A", &["aa"])
        );
    }

    #[test]
    fn a_changed_toolchain_or_mathlib_changes_the_identity() {
        let base = pin("identity", TOOLCHAIN, MATHLIB);
        let here = identity(&base, None);
        for other in [
            pin("toolchain", "leanprover/lean4:v4.36.0", MATHLIB),
            pin(
                "mathlib",
                TOOLCHAIN,
                "1111111111111111111111111111111111111111",
            ),
        ] {
            let theirs = identity(&other, None);
            assert_ne!(here, theirs);
            assert_ne!(
                key(&here, "std.set.mod", b"lemma A", &[]),
                key(&theirs, "std.set.mod", b"lemma A", &[])
            );
            let _ = std::fs::remove_dir_all(&other.directory);
        }
        let _ = std::fs::remove_dir_all(&base.directory);
    }

    /// The identity names what a pin supplies by content and not by the path it sits at: two checkouts
    /// of one pin share their entries, which is why `std/` is compiled once per pin and not once per
    /// workspace.
    #[test]
    fn one_pin_at_two_paths_is_one_identity() {
        let one = pin("path-one", TOOLCHAIN, MATHLIB);
        let other = pin("path-two", TOOLCHAIN, MATHLIB);
        assert_eq!(identity(&one, None), identity(&other, None));
        let _ = std::fs::remove_dir_all(&one.directory);
        let _ = std::fs::remove_dir_all(&other.directory);
    }

    /// The oleans a pin's build holds are imported by emitted modules and are not emitted modules, so
    /// their content is the only thing that names them: a rebuilt library is another identity.
    #[test]
    fn a_rebuilt_pin_olean_changes_the_identity() {
        let rebuilt = pin("rebuilt", TOOLCHAIN, MATHLIB);
        let before = identity(&rebuilt, None);
        std::fs::write(
            rebuilt.directory.join(ARTEFACTS).join("Test.olean"),
            b"rebuilt",
        )
        .expect("a rebuilt olean");
        assert_ne!(before, identity(&rebuilt, None));
        std::fs::create_dir_all(rebuilt.directory.join(ARTEFACTS).join("Nested"))
            .expect("a module directory");
        let before = identity(&rebuilt, None);
        std::fs::write(
            rebuilt.directory.join(ARTEFACTS).join("Nested/Test.olean"),
            b"olean",
        )
        .expect("a new olean");
        assert_ne!(before, identity(&rebuilt, None));
        let _ = std::fs::remove_dir_all(&rebuilt.directory);
    }

    /// A package beside the pin is an input through the manifest: an emitted olean is compiled against
    /// Mathlib's dependency set, and a key naming Mathlib's revision alone would reuse the olean of a
    /// dependency that moved.
    #[test]
    fn a_changed_package_changes_the_identity() {
        let before = pin("package", TOOLCHAIN, MATHLIB);
        let here = identity(&before, None);
        let mut after = pin("package-other", TOOLCHAIN, MATHLIB);
        after.manifest = manifest(MATHLIB, "1111111111111111111111111111111111111111");
        assert_ne!(here, identity(&after, None));
        let _ = std::fs::remove_dir_all(&before.directory);
        let _ = std::fs::remove_dir_all(&after.directory);
    }

    /// The tree a `--lean-root` adds is named by its content too: a path names a build that can be
    /// rebuilt under it.
    #[test]
    fn a_changed_added_tree_changes_the_identity() {
        let bases = pin("added", TOOLCHAIN, MATHLIB);
        let tree = std::env::temp_dir().join(format!(
            "ledger-certify-cache-{}-added-tree",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tree);
        std::fs::create_dir_all(&tree).expect("a tree");
        std::fs::write(tree.join("Test.olean"), b"one").expect("an olean");
        let before = identity(&bases, Some(&tree));
        assert_ne!(identity(&bases, None), before);
        std::fs::write(tree.join("Test.olean"), b"two").expect("a rebuilt olean");
        assert_ne!(before, identity(&bases, Some(&tree)));
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&bases.directory);
    }

    /// The framing is what makes a key name one input list: without it the name and the source
    /// would shift between the fields and `("ab", "c")` would digest as `("a", "bc")`.
    #[test]
    fn a_field_boundary_is_part_of_the_key() {
        assert_ne!(
            key(IDENTITY, "ab", b"c", &[]),
            key(IDENTITY, "a", b"bc", &[])
        );
    }
}
