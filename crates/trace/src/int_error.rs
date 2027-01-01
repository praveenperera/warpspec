//! TLC's errors in its 32-bit integer arithmetic, told apart by TLC's message

/// The operation TLC's `message` says overflowed its integers, from `Overflow when computing
/// <operation>` (`EC.TLC_MODULE_OVERFLOW`); None for any other message
pub fn overflowed_operation(message: &str) -> Option<&str> {
    let operation = message.strip_prefix("Overflow when computing ")?;
    Some(operation.lines().next().unwrap_or_default().trim())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_overflow_names_its_operation() {
        assert_eq!(
            overflowed_operation("Overflow when computing 2147483647+1\nat line 3"),
            Some("2147483647+1")
        );
        assert_eq!(overflowed_operation("0^0 is undefined."), None);
    }
}
