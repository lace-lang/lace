mod cli;

pub use cli::run;

/// Returns the Lace version string generated for this build.
pub fn version() -> &'static str {
    env!("LACE_VERSION")
}

/// Returns the complete line printed by `lace --version`.
pub fn version_line() -> String {
    format!("lace {}", version())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_line_names_the_executable() {
        assert!(version_line().starts_with("lace "));
    }

    #[test]
    fn version_is_not_empty() {
        assert!(!version().is_empty());
    }
}
