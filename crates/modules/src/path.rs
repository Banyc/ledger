use std::fmt::{self, Display, Formatter};

/// A module path from the crate root: `crate` or `crate::a::b`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Module {
    segments: Vec<String>,
}

impl Module {
    pub fn root() -> Module {
        Module {
            segments: Vec::new(),
        }
    }

    pub fn child(&self, name: &str) -> Module {
        let mut segments = self.segments.clone();
        segments.push(name.to_owned());
        Module { segments }
    }

    pub fn parent(&self) -> Option<Module> {
        let mut segments = self.segments.clone();
        segments.pop()?;
        Some(Module { segments })
    }

    pub fn is_root(&self) -> bool {
        self.segments.is_empty()
    }

    pub fn name(&self) -> Option<&str> {
        self.segments.last().map(String::as_str)
    }
}

impl Display for Module {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "crate")?;
        for segment in &self.segments {
            write!(f, "::{segment}")?;
        }
        Ok(())
    }
}

/// Where a `use` path starts: `crate::`, `self::`, or `super::` repeated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Start {
    Crate,
    This,
    Up(u32),
}

/// A path a `use` line names. The last segment is the symbol; the rest is the module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    pub start: Start,
    pub segments: Vec<String>,
}

impl Named {
    /// The symbol the path ends at.
    pub fn symbol(&self) -> Option<&str> {
        self.segments.last().map(String::as_str)
    }
}

impl Display for Named {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.start {
            Start::Crate => write!(f, "crate")?,
            Start::This => write!(f, "self")?,
            Start::Up(0) => write!(f, "self")?,
            Start::Up(times) => {
                write!(f, "super")?;
                for _ in 1..times {
                    write!(f, "::super")?;
                }
            }
        }
        for segment in &self.segments {
            write!(f, "::{segment}")?;
        }
        Ok(())
    }
}
