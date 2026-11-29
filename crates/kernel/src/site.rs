use std::fmt::{self, Display, Formatter};

/// Where a refusal happened: a declaration, and the step path inside it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Site {
    pub unit: String,
    pub path: Vec<u32>,
}

impl Display for Site {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.unit)?;
        for number in &self.path {
            write!(f, " step {number}")?;
        }
        Ok(())
    }
}

/// The one thing a checker says when it will not accept a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub site: Site,
    pub reason: String,
}

impl Display for Refusal {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.site, self.reason)
    }
}
