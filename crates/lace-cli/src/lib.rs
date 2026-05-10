pub fn version() -> &'static str {
    env!("LACE_VERSION")
}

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
