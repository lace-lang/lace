// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 0 -- %{artifact}

# Fixed-Capacity RPN Formatting

The fixed-capacity RPN application presents successful calculations and every
public non-I/O failure through one bounded byte buffer.
Formatting is a pure transformation: it performs no write, depends on no
provider, and allocates no dynamic storage.
The later output increment can therefore treat the active byte prefix as an
already-complete message rather than interleaving presentation with fallible
I/O.

Every public append operation is transactional.
It first proves that its complete message fits in the remaining capacity, then
and only then changes the destination.
Insufficient capacity reports one explicit error and preserves both the active
count and all 128 storage bytes; no prefix is ever truncated into the output.

## Presentation Vocabulary And Bounded Storage

Input collection owns detection of the 257th byte, but formatting accepts that
typed error without depending on collection or I/O.
The tokenizer and evaluator vocabularies repeat the boundaries established by
their standalone fixtures.
Keeping those values typed until this presentation boundary prevents an
earlier phase from freezing human-readable text into its semantic contract.

```lace
enum RPNInputError
{
    case InputTooLong
}

enum RPNTokenizationError
{
    case MalformedToken(offset: Int32)
    case IntegerOutOfRange(offset: Int32)
}

enum RPNEvaluationError
{
    case StackUnderflow
    case StackOverflow
    case UnknownOperator(spelling: Byte)
    case ArithmeticOverflow
    case DivisionByZero
    case IncompleteExpression
    case ExtraOperands
}

enum RPNFormattingError
{
    case OutputCapacityExceeded
}

struct RPNFormattedOutput
{
    var storage: Array<128, Byte>
    var count: Int32
}
```

Only `storage[0]` through `storage[count - 1]` belong to the logical output.
The remaining initialized bytes are inactive capacity.
The destination invariant is `0 <= count <= 128`; every append operation
preserves it on success and failure.

The five entry points below are the complete public formatting boundary.
Their error argument remains typed, so adding transport later cannot confuse a
presentation failure with a provider failure.

```lace
func append_rpn_result(
    value: Int32,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return append_decimal_message(
        "",
        value,
        "\n",
        to: inout output)
}

func append_rpn_input_error(
    error: RPNInputError,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return match error
    {
    case .InputTooLong: append_static_message(
        "error: input exceeds 256 bytes\n",
        to: inout output)
    }
}

func append_rpn_tokenization_error(
    error: RPNTokenizationError,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return match error
    {
    case .MalformedToken(let offset): append_decimal_message(
        "error: malformed token at byte ",
        offset,
        "\n",
        to: inout output)
    case .IntegerOutOfRange(let offset): append_decimal_message(
        "error: integer out of range at byte ",
        offset,
        "\n",
        to: inout output)
    }
}

func append_rpn_evaluation_error(
    error: RPNEvaluationError,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return match error
    {
    case .StackUnderflow: append_static_message(
        "error: stack underflow\n",
        to: inout output)
    case .StackOverflow: append_static_message(
        "error: stack overflow\n",
        to: inout output)
    case .UnknownOperator(let spelling): append_decimal_message(
        "error: unknown operator byte ",
        Core.int32(spelling),
        "\n",
        to: inout output)
    case .ArithmeticOverflow: append_static_message(
        "error: arithmetic overflow\n",
        to: inout output)
    case .DivisionByZero: append_static_message(
        "error: division by zero\n",
        to: inout output)
    case .IncompleteExpression: append_static_message(
        "error: incomplete expression\n",
        to: inout output)
    case .ExtraOperands: append_static_message(
        "error: extra operands\n",
        to: inout output)
    }
}

func append_rpn_formatting_error(
    error: RPNFormattingError,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return match error
    {
    case .OutputCapacityExceeded: append_static_message(
        "error: output capacity exceeded\n",
        to: inout output)
    }
}
```

## Preflighting Complete Messages

Static fragments are observed through the compiler-authenticated `String`
operations rather than a foreign layout.
The `Int32` count is sufficient because every fragment in this closed phrase
table is shorter than the 128-byte destination; a later generalized formatter
would need a correspondingly generalized length contract.

`append_static_message` and `append_decimal_message` are the only routines that
turn a public formatting request into byte mutations.
Both calculate the complete required size before calling an unchecked writer.
Once that proof succeeds, the writers contain no fallible operation, so a
successful preflight is the transaction's commit point.

```lace
func static_string_byte_count(text: String) -> Int32
{
    var byte_count: Int32 = 0
    while byte_count < Core.utf8_code_unit_count(of: text)
    {
        byte_count = byte_count + 1
    }
    return byte_count
}

func decimal_byte_count(value: Int32) -> Int32
{
    var remaining = value
    var byte_count: Int32 = 0

    // Keeping the magnitude non-positive makes `Int32.min` ordinary input:
    // the implementation never attempts to construct positive 2147483648.
    //
    if remaining < 0
    {
        byte_count = 1
    }
    else
    {
        remaining = 0 - remaining
    }

    if remaining < 0 {} else { return byte_count + 1 }
    while remaining < 0
    {
        byte_count = byte_count + 1
        remaining = remaining / 10
    }
    return byte_count
}

func complete_message_fits(
    output: RPNFormattedOutput,
    required_byte_count: Int32
) -> Bool
{
    let remaining_capacity = 128 - output.count
    if remaining_capacity < required_byte_count { return false }
    return true
}

func formatting_success() -> Core.Result<Unit, RPNFormattingError>
{
    return Core.Result<Unit, RPNFormattingError>.Success(())
}

func formatting_capacity_failure() -> Core.Result<Unit, RPNFormattingError>
{
    return Core.Result<Unit, RPNFormattingError>.Failure(
        RPNFormattingError.OutputCapacityExceeded())
}

func append_static_message(
    message: String,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    let required_byte_count = static_string_byte_count(message)
    if complete_message_fits(output, required_byte_count) {} else
    {
        return formatting_capacity_failure()
    }
    append_static_fragment_unchecked(message, to: inout output)
    return formatting_success()
}

func append_decimal_message(
    prefix: String,
    value: Int32,
    suffix: String,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    let prefix_byte_count = static_string_byte_count(prefix)
    let value_byte_count = decimal_byte_count(value)
    let suffix_byte_count = static_string_byte_count(suffix)
    let prefix_and_value_count = prefix_byte_count + value_byte_count
    let required_byte_count = prefix_and_value_count + suffix_byte_count
    if complete_message_fits(output, required_byte_count) {} else
    {
        return formatting_capacity_failure()
    }

    append_static_fragment_unchecked(prefix, to: inout output)
    append_decimal_unchecked(value, to: inout output)
    append_static_fragment_unchecked(suffix, to: inout output)
    return formatting_success()
}
```

## Writing Proven-Fitting Fragments And Integers

The unchecked writers are deliberately private implementation vocabulary.
Their shared precondition is that the caller has reserved enough remaining
capacity for the complete operation; neither routine performs a partial
capacity check of its own.

Static fragments copy their UTF-8 code units in reading order.
Decimal digits are emitted from right to left into their final places, using a
non-positive working value throughout.
For a negative dividend, the remainder is between -9 and 0, so negating that
single digit is safe even when the original value is `Int32.min`.

```lace
func append_static_fragment_unchecked(
    fragment: String,
    to output: inout RPNFormattedOutput
)
{
    let fragment_byte_count = static_string_byte_count(fragment)
    var fragment_index: Int32 = 0
    while fragment_index < fragment_byte_count
    {
        output.storage[output.count] = Core.utf8_code_unit(
            of: fragment,
            at: fragment_index)
        output.count = output.count + 1
        fragment_index = fragment_index + 1
    }
}

func ascii_digit_byte(digit: Int32) -> Byte
{
    let digits: Array<10, Byte> = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
    return digits[digit]
}

func append_decimal_unchecked(
    value: Int32,
    to output: inout RPNFormattedOutput
)
{
    let start = output.count
    let byte_count = decimal_byte_count(value)
    let end = start + byte_count
    var digit_position = end - 1
    var remaining = value

    if remaining < 0
    {
        output.storage[start] = 45
    }
    else
    {
        remaining = 0 - remaining
    }

    if remaining < 0
    {
        while remaining < 0
        {
            let negative_digit = remaining % 10
            let digit = 0 - negative_digit
            output.storage[digit_position] = ascii_digit_byte(digit)
            digit_position = digit_position - 1
            remaining = remaining / 10
        }
    }
    else
    {
        output.storage[digit_position] = ascii_digit_byte(0)
    }
    output.count = end
}
```

## Observing The Black-Box Contract

The oracle compares the complete active prefix with an expected static
`String` through authenticated UTF-8 code-unit observation.
It never assumes a foreign string layout and never grants inactive capacity
semantic meaning.

```lace
func int32_values_are_equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func formatted_output_is_empty() -> RPNFormattedOutput
{
    return RPNFormattedOutput(storage: [0; 128], count: 0)
}

func formatting_succeeded(
    result: Core.Result<Unit, RPNFormattingError>
) -> Bool
{
    return match result
    {
    case .Success(_): true
    case .Failure(_): false
    }
}

func formatting_exceeded_capacity(
    result: Core.Result<Unit, RPNFormattingError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error): match error
        {
        case .OutputCapacityExceeded: true
        }
    }
}

func formatted_output_matches(
    output: RPNFormattedOutput,
    expected: String
) -> Bool
{
    let expected_count = static_string_byte_count(expected)
    var index: Int32 = 0
    while index < output.count
    {
        let next_index = index + 1
        if expected_count < next_index
        {
            return false
        }
        let actual = Core.int32(output.storage[index])
        let wanted = Core.int32(Core.utf8_code_unit(of: expected, at: index))
        if int32_values_are_equal(actual, wanted) {} else { return false }
        index = index + 1
    }
    return int32_values_are_equal(output.count, expected_count)
}

func storage_is_unchanged(
    before: RPNFormattedOutput,
    after: RPNFormattedOutput
) -> Bool
{
    if int32_values_are_equal(before.count, after.count) {} else { return false }
    var index: Int32 = 0
    while index < 128
    {
        let old_byte = Core.int32(before.storage[index])
        let new_byte = Core.int32(after.storage[index])
        if int32_values_are_equal(old_byte, new_byte) {} else { return false }
        index = index + 1
    }
    return true
}
```

Small adapters keep the oracle concerned only with public entry points and
exact observable messages.
Each adapter starts with an empty destination so that an incorrect shared
prefix, dynamic field, newline, count, or inactive-byte read fails in-process.

```lace
func result_formats_as(value: Int32, expected: String) -> Bool
{
    var output = formatted_output_is_empty()
    let result = append_rpn_result(value, to: inout output)
    if formatting_succeeded(result) {} else { return false }
    return formatted_output_matches(output, expected)
}

func input_error_formats_as(error: RPNInputError, expected: String) -> Bool
{
    var output = formatted_output_is_empty()
    let result = append_rpn_input_error(error, to: inout output)
    if formatting_succeeded(result) {} else { return false }
    return formatted_output_matches(output, expected)
}

func tokenization_error_formats_as(
    error: RPNTokenizationError,
    expected: String
) -> Bool
{
    var output = formatted_output_is_empty()
    let result = append_rpn_tokenization_error(error, to: inout output)
    if formatting_succeeded(result) {} else { return false }
    return formatted_output_matches(output, expected)
}

func evaluation_error_formats_as(
    error: RPNEvaluationError,
    expected: String
) -> Bool
{
    var output = formatted_output_is_empty()
    let result = append_rpn_evaluation_error(error, to: inout output)
    if formatting_succeeded(result) {} else { return false }
    return formatted_output_matches(output, expected)
}

func formatting_error_formats_as(
    error: RPNFormattingError,
    expected: String
) -> Bool
{
    var output = formatted_output_is_empty()
    let result = append_rpn_formatting_error(error, to: inout output)
    if formatting_succeeded(result) {} else { return false }
    return formatted_output_matches(output, expected)
}
```

## Decimal And Phrase Coverage

The result cases freeze zero, both signs, and both `Int32` extrema.
The error cases freeze every public tokenizer, evaluator, and formatting
failure, including both ends of the tokenizer's possible offset range and
printable plus nonprinting unknown-operator bytes.

```lace
func every_result_spelling_is_stable() -> Bool
{
    if result_formats_as(0, "0\n") {} else { return false }
    if result_formats_as(42, "42\n") {} else { return false }
    if result_formats_as(-42, "-42\n") {} else { return false }
    if result_formats_as(2147483647, "2147483647\n") {} else { return false }
    return result_formats_as(-2147483648, "-2147483648\n")
}

func every_input_and_tokenization_error_spelling_is_stable() -> Bool
{
    if input_error_formats_as(
        RPNInputError.InputTooLong(),
        "error: input exceeds 256 bytes\n")
    {} else { return false }

    if tokenization_error_formats_as(
        RPNTokenizationError.MalformedToken(offset: 0),
        "error: malformed token at byte 0\n")
    {} else { return false }
    if tokenization_error_formats_as(
        RPNTokenizationError.MalformedToken(offset: 255),
        "error: malformed token at byte 255\n")
    {} else { return false }
    if tokenization_error_formats_as(
        RPNTokenizationError.IntegerOutOfRange(offset: 0),
        "error: integer out of range at byte 0\n")
    {} else { return false }
    return tokenization_error_formats_as(
        RPNTokenizationError.IntegerOutOfRange(offset: 255),
        "error: integer out of range at byte 255\n")
}

func every_evaluation_error_spelling_is_stable() -> Bool
{
    if evaluation_error_formats_as(
        RPNEvaluationError.StackUnderflow(),
        "error: stack underflow\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.StackOverflow(),
        "error: stack overflow\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.UnknownOperator(spelling: 63),
        "error: unknown operator byte 63\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.UnknownOperator(spelling: 255),
        "error: unknown operator byte 255\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.ArithmeticOverflow(),
        "error: arithmetic overflow\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.DivisionByZero(),
        "error: division by zero\n")
    {} else { return false }
    if evaluation_error_formats_as(
        RPNEvaluationError.IncompleteExpression(),
        "error: incomplete expression\n")
    {} else { return false }
    return evaluation_error_formats_as(
        RPNEvaluationError.ExtraOperands(),
        "error: extra operands\n")
}

func formatting_error_spelling_is_stable() -> Bool
{
    return formatting_error_formats_as(
        RPNFormattingError.OutputCapacityExceeded(),
        "error: output capacity exceeded\n")
}
```

## Capacity And Transactionality

The dynamic out-of-range message occupies forty bytes when its offset is 255.
Prefilling 88 bytes leaves exactly enough capacity; prefilling 89 leaves one
byte too little.
The success case proves that the formatter appends instead of replacing, while
the failure case compares every destination byte, including inactive storage,
to prove that preflight precedes mutation.

```lace
func output_prefilled_with_periods(active_count: Int32) -> RPNFormattedOutput
{
    return RPNFormattedOutput(storage: [46; 128], count: active_count)
}

func exactly_full_dynamic_error_succeeds() -> Bool
{
    var output = output_prefilled_with_periods(88)
    let result = append_rpn_tokenization_error(
        RPNTokenizationError.IntegerOutOfRange(offset: 255),
        to: inout output)
    if formatting_succeeded(result) {} else { return false }
    if int32_values_are_equal(output.count, 128) {} else { return false }

    var index: Int32 = 0
    while index < 88
    {
        if int32_values_are_equal(Core.int32(output.storage[index]), 46)
        {} else { return false }
        index = index + 1
    }

    let message = "error: integer out of range at byte 255\n"
    let message_byte_count = static_string_byte_count(message)
    var message_index: Int32 = 0
    while message_index < message_byte_count
    {
        let actual = Core.int32(output.storage[88 + message_index])
        let wanted = Core.int32(Core.utf8_code_unit(
            of: message,
            at: message_index))
        if int32_values_are_equal(actual, wanted) {} else { return false }
        message_index = message_index + 1
    }
    return true
}

func one_byte_short_dynamic_error_is_atomic() -> Bool
{
    var output = output_prefilled_with_periods(89)
    let before = output
    let result = append_rpn_tokenization_error(
        RPNTokenizationError.IntegerOutOfRange(offset: 255),
        to: inout output)
    if formatting_exceeded_capacity(result) {} else { return false }
    return storage_is_unchanged(before, output)
}
```

## Executable Oracle

Each status identifies one contract family without relying on output or an
external harness-side oracle.

```lace
func main() -> Int32
{
    if every_result_spelling_is_stable() {} else { return 1 }
    if every_input_and_tokenization_error_spelling_is_stable()
    {} else { return 2 }
    if every_evaluation_error_spelling_is_stable() {} else { return 3 }
    if formatting_error_spelling_is_stable() {} else { return 4 }
    if exactly_full_dynamic_error_succeeds() {} else { return 5 }
    if one_byte_short_dynamic_error_is_atomic() {} else { return 6 }
    return 0
}
```
