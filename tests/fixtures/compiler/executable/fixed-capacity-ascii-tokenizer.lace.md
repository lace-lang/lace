// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 0 -- %{artifact}

# Fixed-Capacity ASCII Tokenization

The fixed-capacity RPN application separates pure input interpretation from
collection, evaluation, and presentation.
A **maximal input run** is one nonempty sequence of adjacent non-whitespace
bytes.
Tokenization partitions the active input prefix into those runs and interprets
each complete run as a signed decimal integer or a one-byte punctuation token.

The scanner consumes only an `Array<256, Byte>` and its active count.
The caller establishes that the count lies between zero and 256; detecting a
257th byte belongs to input collection.
This file makes no `String`, Unicode, dynamic-storage, I/O, or foreign-layout
claim.

## Tokens, Errors, And Active Storage

An integer token already contains its exact `Int32` value.
An operator token instead preserves its source byte so the evaluator can
distinguish the five supported spellings from other ASCII punctuation.
Malformed runs and out-of-range integers carry the zero-based offset at which
their maximal run starts.

```lace
enum RPNToken
{
    case Integer(value: Int32)
    case Operator(spelling: Byte)
}

enum RPNTokenizationError
{
    case MalformedToken(offset: Int32)
    case IntegerOutOfRange(offset: Int32)
}

struct RPNTokenSequence
{
    let storage: Array<128, RPNToken>
    let count: Int32
}
```

Only `storage[0]` through `storage[count - 1]` belong to the logical token
sequence.
The remaining initialized elements are inactive capacity, not input tokens.
There is no token-capacity error: `n` nonempty whitespace-separated runs
require at least `2n - 1` bytes, so 129 runs cannot fit in 256 bytes.

`tokenize_rpn_input` reports content failures as ordinary `Core.Result`
values.
It never traps while parsing an integer, and it never examines bytes at or
after `active_count`.

```lace
func tokenize_rpn_input(
    input: Array<256, Byte>,
    active_count: Int32
) -> Core.Result<RPNTokenSequence, RPNTokenizationError>
{
    var storage: Array<128, RPNToken> =
        [RPNToken.Integer(value: 0); 128]
    var token_count: Int32 = 0
    var input_offset: Int32 = 0

    // Each iteration either skips one whitespace byte or consumes one complete
    // maximal run. Run interpretation never fragments adjacent bytes into
    // convenient tokens, so a spelling such as `1+2` remains one malformed
    // run rather than becoming three tokens.
    //
    while input_offset < active_count
    {
        if input_byte_is_ascii_whitespace(input[input_offset])
        {
            input_offset = input_offset + 1
        }
        else
        {
            let run_start = input_offset
            let run_end = get_maximal_input_run_end(
                input,
                run_start,
                active_count)
            let interpreted = get_rpn_token_for_maximal_input_run(
                input,
                run_start,
                run_end)
            match interpreted
            {
            case .Success(let token):
                storage[token_count] = token
                token_count = token_count + 1
                input_offset = run_end
            case .Failure(let error):
                return Core.Result<
                    RPNTokenSequence,
                    RPNTokenizationError
                >.Failure(error)
            }
        }
    }

    let sequence = RPNTokenSequence(
        storage: storage,
        count: token_count)
    return Core.Result<
        RPNTokenSequence,
        RPNTokenizationError
    >.Success(sequence)
}
```

## Discovering And Classifying Maximal Runs

Byte classification is deliberately numeric and ASCII-specific.
`Core.int32` is a total exact observation of `Byte`; using it here grants
neither integer operations nor a character identity to `Byte` itself.
The half-open punctuation ranges enumerate the visible ASCII bytes that are
neither letters, digits, nor space.

```lace
func int32_values_are_equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func input_byte_is_ascii_whitespace(byte: Byte) -> Bool
{
    let code = Core.int32(byte)
    if int32_values_are_equal(code, 9) { return true }
    if int32_values_are_equal(code, 10) { return true }
    if int32_values_are_equal(code, 11) { return true }
    if int32_values_are_equal(code, 12) { return true }
    if int32_values_are_equal(code, 13) { return true }
    return int32_values_are_equal(code, 32)
}

func int32_is_in_half_open_range(
    value: Int32,
    lower_bound: Int32,
    upper_bound: Int32
) -> Bool
{
    if value < lower_bound { return false }
    return value < upper_bound
}

func input_byte_is_ascii_digit(byte: Byte) -> Bool
{
    return int32_is_in_half_open_range(Core.int32(byte), 48, 58)
}

func input_byte_is_ascii_punctuation(byte: Byte) -> Bool
{
    let code = Core.int32(byte)
    if int32_is_in_half_open_range(code, 33, 48) { return true }
    if int32_is_in_half_open_range(code, 58, 65) { return true }
    if int32_is_in_half_open_range(code, 91, 97) { return true }
    return int32_is_in_half_open_range(code, 123, 127)
}

func get_maximal_input_run_end(
    input: Array<256, Byte>,
    run_start: Int32,
    active_count: Int32
) -> Int32
{
    var run_end = run_start + 1
    var scanning = true
    while scanning
    {
        if run_end < active_count
        {
            if input_byte_is_ascii_whitespace(input[run_end])
            {
                scanning = false
            }
            else
            {
                run_end = run_end + 1
            }
        }
        else
        {
            scanning = false
        }
    }
    return run_end
}
```

A one-byte punctuation run becomes an operator token regardless of whether
the evaluator understands it.
Every other run is sent intact to the decimal parser; that one path owns both
integer grammar validation and overflow classification.

```lace
func get_rpn_token_for_maximal_input_run(
    input: Array<256, Byte>,
    run_start: Int32,
    run_end: Int32
) -> Core.Result<RPNToken, RPNTokenizationError>
{
    if int32_values_are_equal(run_end - run_start, 1)
    {
        let byte = input[run_start]
        if input_byte_is_ascii_punctuation(byte)
        {
            return Core.Result<
                RPNToken,
                RPNTokenizationError
            >.Success(RPNToken.Operator(spelling: byte))
        }
    }
    return get_decimal_integer_token(input, run_start, run_end)
}
```

## Parsing Without Overflow

The decimal parser accumulates the negative value of the digits.
That representation can express the asymmetric `Int32` minimum directly.
Before multiplying by ten and subtracting the next digit, it compares the
current accumulator with `-214748364`.
An equal accumulator admits a final digit through 8 for negative spellings and
through 7 for positive spellings; a smaller accumulator cannot accept another
digit.
Consequently every executed arithmetic operation is already proven in range,
including the final `0 - accumulator` for a positive result.

```lace
func next_decimal_digit_fits_int32(
    negative_accumulator: Int32,
    digit: Int32,
    spelling_is_negative: Bool
) -> Bool
{
    if negative_accumulator < -214748364 { return false }
    if -214748364 < negative_accumulator { return true }
    if spelling_is_negative { return digit < 9 }
    return digit < 8
}

func get_decimal_integer_token(
    input: Array<256, Byte>,
    run_start: Int32,
    run_end: Int32
) -> Core.Result<RPNToken, RPNTokenizationError>
{
    var digit_offset = run_start
    var spelling_is_negative = false
    let first_code = Core.int32(input[run_start])
    if int32_values_are_equal(first_code, 43)
    {
        digit_offset = digit_offset + 1
    }
    else
    {
        if int32_values_are_equal(first_code, 45)
        {
            spelling_is_negative = true
            digit_offset = digit_offset + 1
        }
    }

    // A sign without a digit is recognized earlier as one punctuation token.
    // Retaining this guard makes the parser's own grammar contract complete
    // if another caller is added later.
    //
    if int32_values_are_equal(digit_offset, run_end)
    {
        return Core.Result<
            RPNToken,
            RPNTokenizationError
        >.Failure(RPNTokenizationError.MalformedToken(offset: run_start))
    }

    var negative_accumulator: Int32 = 0
    while digit_offset < run_end
    {
        // These named Int32 arithmetic steps preserve the tokenizer contract
        // while recursive overload context propagation remains later implementation.
        //
        let digit_byte = input[digit_offset]
        if input_byte_is_ascii_digit(digit_byte) {} else
        {
            return Core.Result<
                RPNToken,
                RPNTokenizationError
            >.Failure(RPNTokenizationError.MalformedToken(offset: run_start))
        }

        let digit_value = Core.int32(digit_byte)
        let digit = digit_value - 48
        if next_decimal_digit_fits_int32(
            negative_accumulator,
            digit,
            spelling_is_negative
        ) {} else
        {
            return Core.Result<
                RPNToken,
                RPNTokenizationError
            >.Failure(RPNTokenizationError.IntegerOutOfRange(
                offset: run_start))
        }

        let shifted_accumulator = negative_accumulator * 10
        negative_accumulator = shifted_accumulator - digit
        digit_offset = digit_offset + 1
    }

    if spelling_is_negative
    {
        return Core.Result<
            RPNToken,
            RPNTokenizationError
        >.Success(RPNToken.Integer(value: negative_accumulator))
    }
    return Core.Result<
        RPNToken,
        RPNTokenizationError
    >.Success(RPNToken.Integer(value: 0 - negative_accumulator))
}
```

## Observable Contract

The executable oracle checks results only through the public token, error, and
sequence vocabulary.
These small predicates keep each scenario focused on its domain expectation
instead of coupling the proof to scanner helpers.

```lace
func token_is_integer(token: RPNToken, expected: Int32) -> Bool
{
    return match token
    {
    case .Integer(let value): int32_values_are_equal(value, expected)
    case .Operator(_): false
    }
}

func token_is_operator(token: RPNToken, expected: Byte) -> Bool
{
    return match token
    {
    case .Integer(_): false
    case .Operator(let spelling):
        int32_values_are_equal(Core.int32(spelling), Core.int32(expected))
    }
}

func result_has_count(
    result: Core.Result<RPNTokenSequence, RPNTokenizationError>,
    expected: Int32
) -> Bool
{
    return match result
    {
    case .Success(let sequence):
        int32_values_are_equal(sequence.count, expected)
    case .Failure(_): false
    }
}

func result_has_integer(
    result: Core.Result<RPNTokenSequence, RPNTokenizationError>,
    index: Int32,
    expected: Int32
) -> Bool
{
    return match result
    {
    case .Success(let sequence):
        token_is_integer(sequence.storage[index], expected)
    case .Failure(_): false
    }
}

func result_has_operator(
    result: Core.Result<RPNTokenSequence, RPNTokenizationError>,
    index: Int32,
    expected: Byte
) -> Bool
{
    return match result
    {
    case .Success(let sequence):
        token_is_operator(sequence.storage[index], expected)
    case .Failure(_): false
    }
}

func result_is_malformed_at(
    result: Core.Result<RPNTokenSequence, RPNTokenizationError>,
    expected_offset: Int32
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .MalformedToken(let offset):
            int32_values_are_equal(offset, expected_offset)
        case .IntegerOutOfRange(_): false
        }
    }
}

func result_is_out_of_range_at(
    result: Core.Result<RPNTokenSequence, RPNTokenizationError>,
    expected_offset: Int32
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .MalformedToken(_): false
        case .IntegerOutOfRange(let offset):
            int32_values_are_equal(offset, expected_offset)
        }
    }
}

func input_with_prefix<N: Int>(
    prefix: Array<N, Byte>
) -> Array<256, Byte>
{
    var input: Array<256, Byte> = [0; 256]
    var index: Int32 = 0
    while index < prefix.count
    {
        input[index] = prefix[index]
        index = index + 1
    }
    return input
}
```

### Prefix And Whitespace Boundaries

An inactive buffer contributes no tokens even when its storage contains
malformed bytes.
The six whitespace bytes are exactly horizontal tab, line feed, vertical tab,
form feed, carriage return, and space.
Each one separates runs; leading, repeated, and trailing whitespace is ignored.

```lace
func inactive_storage_is_ignored() -> Bool
{
    let inactive: Array<256, Byte> = [255; 256]
    if result_has_count(tokenize_rpn_input(inactive, 0), 0) {} else
    {
        return false
    }

    var active_prefix: Array<256, Byte> = [255; 256]
    active_prefix[0] = 55
    let one = tokenize_rpn_input(active_prefix, 1)
    if result_has_count(one, 1) {} else { return false }
    return result_has_integer(one, 0, 7)
}

func every_ascii_whitespace_byte_separates_runs() -> Bool
{
    let whitespace: Array<6, Byte> = [9, 10, 11, 12, 13, 32]
    var whitespace_index: Int32 = 0
    while whitespace_index < whitespace.count
    {
        var input = input_with_prefix<3>([49, 0, 50])
        input[1] = whitespace[whitespace_index]
        let result = tokenize_rpn_input(input, 3)
        if result_has_count(result, 2) {} else { return false }
        if result_has_integer(result, 0, 1) {} else { return false }
        if result_has_integer(result, 1, 2) {} else { return false }
        whitespace_index = whitespace_index + 1
    }

    let surrounded = input_with_prefix<8>([32, 9, 51, 32, 32, 52, 13, 10])
    let surrounded_result = tokenize_rpn_input(surrounded, 8)
    if result_has_count(surrounded_result, 2) {} else { return false }
    if result_has_integer(surrounded_result, 0, 3) {} else { return false }
    return result_has_integer(surrounded_result, 1, 4)
}
```

### Signed Decimal Integers

The grammar accepts an optional leading sign followed by one or more decimal
digits.
Lone signs remain operator tokens, while all accepted spellings materialize
the complete `Int32` range without trapping.

```lace
func signed_decimal_range_is_exact() -> Bool
{
    let input = input_with_prefix<38>([
        48, 32,
        45, 48, 32,
        43, 48, 32,
        50, 49, 52, 55, 52, 56, 51, 54, 52, 55, 32,
        45, 50, 49, 52, 55, 52, 56, 51, 54, 52, 56, 32,
        43, 49, 55, 32,
        45, 32,
        43
    ])
    let result = tokenize_rpn_input(input, 38)
    if result_has_count(result, 8) {} else { return false }
    if result_has_integer(result, 0, 0) {} else { return false }
    if result_has_integer(result, 1, 0) {} else { return false }
    if result_has_integer(result, 2, 0) {} else { return false }
    if result_has_integer(result, 3, 2147483647) {} else { return false }
    if result_has_integer(result, 4, -2147483648) {} else { return false }
    if result_has_integer(result, 5, 17) {} else { return false }
    if result_has_operator(result, 6, 45) {} else { return false }
    return result_has_operator(result, 7, 43)
}

func adjacent_out_of_range_values_do_not_trap() -> Bool
{
    let positive = input_with_prefix<10>([
        50, 49, 52, 55, 52, 56, 51, 54, 52, 56
    ])
    if result_is_out_of_range_at(tokenize_rpn_input(positive, 10), 0) {} else
    {
        return false
    }

    let negative = input_with_prefix<11>([
        45, 50, 49, 52, 55, 52, 56, 51, 54, 52, 57
    ])
    if result_is_out_of_range_at(tokenize_rpn_input(negative, 11), 0) {} else
    {
        return false
    }

    let leading_zeros = input_with_prefix<15>([
        48, 48, 48, 48, 48,
        50, 49, 52, 55, 52, 56, 51, 54, 52, 56
    ])
    if result_is_out_of_range_at(
        tokenize_rpn_input(leading_zeros, 15),
        0
    ) {} else
    {
        return false
    }

    let positive_after_token = input_with_prefix<12>([
        48, 32,
        50, 49, 52, 55, 52, 56, 51, 54, 52, 56
    ])
    if result_is_out_of_range_at(
        tokenize_rpn_input(positive_after_token, 12),
        2
    ) {} else
    {
        return false
    }

    let very_long_positive: Array<256, Byte> = [57; 256]
    if result_is_out_of_range_at(
        tokenize_rpn_input(very_long_positive, 256),
        0
    ) {} else
    {
        return false
    }

    var very_long_negative: Array<256, Byte> = [57; 256]
    very_long_negative[0] = 45
    return result_is_out_of_range_at(
        tokenize_rpn_input(very_long_negative, 256),
        0)
}
```

### Punctuation And Malformed Runs

Every visible ASCII punctuation byte is a valid one-byte operator token.
This includes punctuation the evaluator will later reject.
A punctuation run longer than one byte is malformed unless the complete run is
a signed integer.

```lace
func every_ascii_punctuation_byte_is_preserved() -> Bool
{
    let punctuation: Array<32, Byte> = [
        33, 34, 35, 36, 37, 38, 39, 40,
        41, 42, 43, 44, 45, 46, 47,
        58, 59, 60, 61, 62, 63, 64,
        91, 92, 93, 94, 95, 96,
        123, 124, 125, 126
    ]
    var index: Int32 = 0
    while index < punctuation.count
    {
        var input: Array<256, Byte> = [0; 256]
        input[0] = punctuation[index]
        let result = tokenize_rpn_input(input, 1)
        if result_has_count(result, 1) {} else { return false }
        if result_has_operator(result, 0, punctuation[index]) {} else
        {
            return false
        }
        index = index + 1
    }
    return true
}

func maximal_run_adjacency_is_not_implicit_tokenization() -> Bool
{
    let separated = tokenize_rpn_input(
        input_with_prefix<3>([49, 32, 50]),
        3)
    if result_has_count(separated, 2) {} else { return false }

    let positive = tokenize_rpn_input(input_with_prefix<2>([43, 50]), 2)
    if result_has_integer(positive, 0, 2) {} else { return false }

    let negative = tokenize_rpn_input(input_with_prefix<2>([45, 50]), 2)
    if result_has_integer(negative, 0, -2) {} else { return false }

    let separated_sign = tokenize_rpn_input(
        input_with_prefix<3>([45, 32, 50]),
        3)
    if result_has_operator(separated_sign, 0, 45) {} else { return false }
    if result_has_integer(separated_sign, 1, 2) {} else { return false }

    if result_is_malformed_at(
        tokenize_rpn_input(input_with_prefix<3>([49, 43, 50]), 3),
        0
    ) {} else
    {
        return false
    }
    if result_is_malformed_at(
        tokenize_rpn_input(input_with_prefix<2>([43, 43]), 2),
        0
    ) {} else
    {
        return false
    }
    if result_is_malformed_at(
        tokenize_rpn_input(input_with_prefix<3>([49, 50, 97]), 3),
        0
    ) {} else
    {
        return false
    }
    if result_is_malformed_at(
        tokenize_rpn_input(input_with_prefix<2>([43, 97]), 2),
        0
    ) {} else
    {
        return false
    }
    return result_is_malformed_at(
        tokenize_rpn_input(input_with_prefix<2>([42, 42]), 2),
        0)
}

func malformed_byte_classes_report_absolute_run_starts() -> Bool
{
    let malformed: Array<7, Byte> = [0, 1, 31, 65, 127, 128, 255]
    var index: Int32 = 0
    while index < malformed.count
    {
        let input = input_with_prefix<3>([49, 32, 0])
        var selected = input
        selected[2] = malformed[index]
        if result_is_malformed_at(
            tokenize_rpn_input(selected, 3),
            2
        ) {} else
        {
            return false
        }
        index = index + 1
    }
    return true
}
```

### Exact Input And Token Capacity

Exactly 256 active bytes remain valid input.
All-whitespace input yields no tokens, while the densest possible
whitespace-separated input yields 128 ordered tokens and uses the complete
token storage without a separate capacity failure.

```lace
func exact_input_and_token_capacity_succeeds() -> Bool
{
    let whitespace: Array<256, Byte> = [32; 256]
    if result_has_count(tokenize_rpn_input(whitespace, 256), 0) {} else
    {
        return false
    }

    var dense: Array<256, Byte> = [32; 256]
    var token_index: Int32 = 0
    while token_index < 128
    {
        dense[token_index * 2] = 48
        token_index = token_index + 1
    }
    dense[0] = 49
    dense[254] = 50
    let result = tokenize_rpn_input(dense, 256)
    if result_has_count(result, 128) {} else { return false }
    if result_has_integer(result, 0, 1) {} else { return false }
    return result_has_integer(result, 127, 2)
}
```

`main` assigns a distinct process result to each contract group so any
regression identifies the failed behavior without turning scanner internals
into a test interface.

```lace
func main() -> Int32
{
    if inactive_storage_is_ignored() {} else { return 1 }
    if every_ascii_whitespace_byte_separates_runs() {} else { return 2 }
    if signed_decimal_range_is_exact() {} else { return 3 }
    if adjacent_out_of_range_values_do_not_trap() {} else { return 4 }
    if every_ascii_punctuation_byte_is_preserved() {} else { return 5 }
    if maximal_run_adjacency_is_not_implicit_tokenization() {} else { return 6 }
    if malformed_byte_classes_report_absolute_run_starts() {} else { return 7 }
    if exact_input_and_token_capacity_succeeds() {} else { return 8 }
    return 0
}
```
