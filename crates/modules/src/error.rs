use std::fmt::{self, Display, Formatter};

/// Something the tree cannot be: a `mod` with no file, a file no `mod` reaches, and so on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The file the error is about, or the file that declared the missing module.
    pub at: String,
    pub message: String,
}

impl Error {
    pub fn new(at: &str, message: String) -> Error {
        Error {
            at: at.to_owned(),
            message,
        }
    }
}

impl Display for Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.at, self.message)
    }
}
