/// Evaluate integer diagnostic arguments without entering recursive standard library formatting
#[macro_export]
macro_rules! integer_diagnostic {
    ($($args:tt)*) => {{
        let _ = format_args!($($args)*);
        String::new()
    }};
}
