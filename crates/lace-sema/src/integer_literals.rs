//! Decoding for integer-literal spellings that have crossed the syntax boundary.
//!
//! The lexer preserves a literal's source spelling so diagnostics and HIR dumps
//! remain reader-facing. Semantic checking, however, needs a radix-independent
//! magnitude that later compiler phases can consume without interpreting source
//! text again. This module is the single boundary between those representations.
//!

/// Why a source integer literal could not become the prototype magnitude carrier.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IntegerLiteralMagnitudeError {
    /// The spelling does not satisfy Lace's radix and separator grammar.
    ///
    InvalidSpelling,
    /// The mathematical magnitude is larger than the prototype's `i128` carrier.
    ///
    ExceedsPrototypeCarrier,
}

/// Why a source integer literal could not directly inhabit `Int32`.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Int32LiteralDecodeError {
    /// The spelling does not satisfy Lace's radix and separator grammar.
    ///
    InvalidSpelling,
    /// The mathematical magnitude is outside the language-level `Int32` range.
    ///
    OutsideInt32Range,
}

/// Decodes one non-negative Lace integer literal into the prototype carrier.
///
/// This function accepts the complete normative spelling grammar: decimal,
/// hexadecimal, and binary digits with optional single underscore separators.
/// A leading sign is not part of an integer literal. The narrow prefix-minus
/// source form is checked separately and applies its sign only after this
/// unsigned magnitude has been decoded.
///
pub(crate) fn decode_integer_literal_magnitude(
    text: &str,
) -> Result<i128, IntegerLiteralMagnitudeError> {
    let (digits, radix) =
        if let Some(digits) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
            (digits, 16)
        } else if let Some(digits) = text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")) {
            (digits, 2)
        } else {
            (text, 10)
        };

    // One scan validates every digit and separator transition while checked
    // accumulation distinguishes valid-but-unrepresentable magnitudes from
    // malformed source spelling.
    //
    let mut value = Some(0_i128);
    let mut saw_digit = false;
    let mut previous_was_separator = false;
    for byte in digits.bytes() {
        if byte == b'_' {
            if !saw_digit || previous_was_separator {
                return Err(IntegerLiteralMagnitudeError::InvalidSpelling);
            }
            previous_was_separator = true;
            continue;
        }

        let digit = char::from(byte)
            .to_digit(radix)
            .ok_or(IntegerLiteralMagnitudeError::InvalidSpelling)?;
        value = value.and_then(|value| {
            value
                .checked_mul(i128::from(radix))
                .and_then(|value| value.checked_add(i128::from(digit)))
        });
        saw_digit = true;
        previous_was_separator = false;
    }

    if !saw_digit || previous_was_separator {
        return Err(IntegerLiteralMagnitudeError::InvalidSpelling);
    }
    value.ok_or(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier)
}

/// Applies a source sign to one separately lexed integer magnitude.
///
/// The CST deliberately keeps `-` outside the literal token. Combining them
/// here, before contextual range checking, admits the asymmetric minimum of a
/// signed type without ever pretending that the unsigned magnitude directly
/// inhabits that type. Negative zero canonicalizes to the mathematical value
/// zero.
pub(crate) fn decode_signed_integer_literal_value(
    magnitude_text: &str,
    is_negative: bool,
) -> Result<i128, IntegerLiteralMagnitudeError> {
    let magnitude = decode_integer_literal_magnitude(magnitude_text)?;
    if is_negative {
        magnitude
            .checked_neg()
            .ok_or(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier)
    } else {
        Ok(magnitude)
    }
}

/// Decodes and bounds-checks one non-negative Lace `Int32` literal.
///
/// Keeping the language-level bound beside source decoding gives runtime and
/// compile-time materialization one definition of which literal spellings can
/// directly inhabit `Int32`.
///
pub(crate) fn decode_int32_literal_value(text: &str) -> Result<i32, Int32LiteralDecodeError> {
    let magnitude = match decode_integer_literal_magnitude(text) {
        Ok(magnitude) => magnitude,
        Err(IntegerLiteralMagnitudeError::InvalidSpelling) => {
            return Err(Int32LiteralDecodeError::InvalidSpelling);
        }
        Err(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier) => {
            return Err(Int32LiteralDecodeError::OutsideInt32Range);
        }
    };
    i32::try_from(magnitude).map_err(|_| Int32LiteralDecodeError::OutsideInt32Range)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_every_normative_radix_and_digit_separator_form() {
        for (text, expected) in [
            ("42", 42),
            ("1_000_000", 1_000_000),
            ("0xFF", 255),
            ("0Xff_ff", 65_535),
            ("0b1010", 10),
            ("0B1010_0101", 165),
        ] {
            assert_eq!(decode_integer_literal_magnitude(text), Ok(expected));
        }
    }

    #[test]
    fn distinguishes_invalid_spelling_from_carrier_overflow() {
        for text in ["", "0x", "0b", "_1", "1_", "1__0", "0x_FF", "0o7"] {
            assert_eq!(
                decode_integer_literal_magnitude(text),
                Err(IntegerLiteralMagnitudeError::InvalidSpelling),
                "{text:?} should violate the literal spelling grammar",
            );
        }

        assert_eq!(
            decode_integer_literal_magnitude("0x80000000000000000000000000000000"),
            Err(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier),
        );
        assert_eq!(
            decode_integer_literal_magnitude("999999999999999999999999999999999999999999__0"),
            Err(IntegerLiteralMagnitudeError::InvalidSpelling),
            "grammar validation must continue after accumulation overflows",
        );
    }

    #[test]
    fn applies_the_int32_bound_after_decoding_the_source_spelling() {
        assert_eq!(decode_int32_literal_value("0x7FFF_FFFF"), Ok(i32::MAX));
        assert_eq!(
            decode_int32_literal_value("0x8000_0000"),
            Err(Int32LiteralDecodeError::OutsideInt32Range),
        );
        assert_eq!(
            decode_int32_literal_value("0x80000000000000000000000000000000"),
            Err(Int32LiteralDecodeError::OutsideInt32Range),
        );
    }

    #[test]
    fn applies_a_separate_prefix_sign_before_contextual_range_checking() {
        assert_eq!(
            decode_signed_integer_literal_value("9_223_372_036_854_775_808", true),
            Ok(i128::from(i64::MIN)),
        );
        assert_eq!(decode_signed_integer_literal_value("0", true), Ok(0));
        assert_eq!(
            decode_signed_integer_literal_value("7FFF_FFFF", true),
            Err(IntegerLiteralMagnitudeError::InvalidSpelling),
            "radix digits still require their lexical prefix",
        );
    }
}
