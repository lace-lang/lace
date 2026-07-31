# The Fixed-Capacity ASCII RPN Calculator

This program is the integrated application proof for Lace's first bounded
byte-I/O epoch.
It reads at most 256 bytes from standard input, interprets one complete ASCII
RPN expression, and writes either one result or one diagnostic.
The storage bounds are application policy rather than hidden runtime limits:
input, tokens, operands, and presentation each use an explicit fixed array plus
an active count.

The main challenge is keeping four independently fallible stages honest.
Input collection distinguishes exact capacity from a 257th byte without
converting provider counts implicitly.
Tokenization and evaluation remain pure transformations with typed failures.
Presentation completes one bounded message before transport, while transport
treats a failed diagnostic as terminal so error reporting cannot recurse.

The document presents the pure core first: tokenization, evaluation, and
formatting retain the contracts established by their focused component proofs.
It then builds the effectful shell from collection, response selection, and
transport; only collection and transport depend on POSIX. At runtime, data
crosses that shell in the expected order: collect one bounded input, run the
pure phases, then perform one complete output transfer.

```lace
import POSIX
```

## Tokenizing Fixed-Capacity ASCII Input

The fixed-capacity RPN application separates pure input interpretation from
collection, evaluation, and presentation.
A **maximal input run** is one nonempty sequence of adjacent non-whitespace
bytes.
Tokenization partitions the active input prefix into those runs and interprets
each complete run as a signed decimal integer or a one-byte punctuation token.

The scanner consumes only an `Array<256, Byte>` and its active count.
The caller establishes that the count lies between zero and 256; detecting a
257th byte belongs to input collection.
This chapter makes no `String`, Unicode, dynamic-storage, I/O, or
foreign-layout claim.

### Tokens, Errors, And Active Storage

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

### Discovering And Classifying Maximal Runs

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

### Parsing Without Overflow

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
        // These named Int32 arithmetic steps keep the operand types explicit
        // and make the following overflow proof readable.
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

## Evaluating Tokens With A Fixed Stack

The fixed-capacity RPN application separates pure evaluation from tokenization,
input collection, output formatting, and I/O.
Its evaluator consumes the tokenizer's logical token sequence from left to
right and returns either one `Int32` result or one explicit evaluation error.
It neither scans input bytes nor parses integer spellings; its only byte-level
decision classifies the spelling already retained by an operator token.

The operand stack is an `Array<32, Int32>` plus the number of active elements.
Only the active prefix belongs to the abstract stack.
Removing two operands and pushing one result therefore overwrites the former
left-operand slot and decreases the active count by one.
Inactive elements have no semantic meaning, and the evaluator never exposes
their storage or its address.

### Tokens, Results, And Evaluation Failures

An integer token pushes its value.
An operator token names one of five binary operations by its original byte.
The evaluator rejects another punctuation byte before asking whether the
current stack has enough operands, because an unknown operation is not made
meaningful by the surrounding stack state.

```lace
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

enum RPNBinaryOperation
{
    case Addition
    case Subtraction
    case Multiplication
    case Division
    case Remainder
}
```

`evaluate_rpn_tokens` expects the tokenizer invariant
`0 <= tokens.count <= 128`.
It reads no inactive token, reports the 33rd simultaneously live operand as
`StackOverflow`, and reports a supported binary operator with fewer than two
operands as `StackUnderflow`.
After all tokens, exactly one active operand is success; no active operand is
an incomplete expression, and two or more are extra operands.

Arithmetic is checked as part of evaluation rather than delegated to a trap.
Every operation first proves that its mathematical result is representable
and that division's preconditions hold.
The standard `Int32` operation therefore executes only after the evaluator has
established that it cannot trap.

```lace
func evaluate_rpn_tokens(
    tokens: RPNTokenSequence
) -> Core.Result<Int32, RPNEvaluationError>
{
    var operands: Array<32, Int32> = [0; 32]
    var active_operand_count: Int32 = 0
    var token_index: Int32 = 0

    // An integer extends the active prefix only when a corresponding Array
    // place exists. An operator is classified first, then reads the top as its
    // right operand and the next element as its left operand. The stack is not
    // changed until checked arithmetic succeeds.
    //
    while token_index < tokens.count
    {
        match tokens.storage[token_index]
        {
        case .Integer(let value):
            if active_operand_count < 32
            {
                operands[active_operand_count] = value
                active_operand_count = active_operand_count + 1
            }
            else
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.StackOverflow())
            }

        case .Operator(let spelling):
            let classified = get_rpn_binary_operation(spelling)
            match classified
            {
            case .Failure(let error):
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(error)

            case .Success(let operation):
                if active_operand_count < 2
                {
                    return Core.Result<
                        Int32,
                        RPNEvaluationError
                    >.Failure(RPNEvaluationError.StackUnderflow())
                }

                let right = operands[active_operand_count - 1]
                let left = operands[active_operand_count - 2]
                let calculated = get_checked_rpn_binary_result(
                    operation,
                    left,
                    right)
                match calculated
                {
                case .Failure(let error):
                    return Core.Result<
                        Int32,
                        RPNEvaluationError
                    >.Failure(error)

                case .Success(let value):
                    operands[active_operand_count - 2] = value
                    active_operand_count = active_operand_count - 1
                }
            }
        }
        token_index = token_index + 1
    }

    // The token loop preserves a complete active prefix, so expression shape
    // depends only on the final count. Reading element zero is delayed until
    // the count proves that place active.
    //
    if active_operand_count < 1
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Failure(RPNEvaluationError.IncompleteExpression())
    }
    if 1 < active_operand_count
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Failure(RPNEvaluationError.ExtraOperands())
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(operands[0])
}
```

### Classifying Operator Tokens

Operator classification is independent of stack state and arithmetic.
The tokenizer admits every one-byte ASCII punctuation token, so the evaluator
maps exactly the five calculator spellings and preserves any other byte in an
`UnknownOperator` error.

```lace
func get_rpn_binary_operation(
    spelling: Byte
) -> Core.Result<RPNBinaryOperation, RPNEvaluationError>
{
    let code = Core.int32(spelling)
    if int32_values_are_equal(code, 43)
    {
        return Core.Result<
            RPNBinaryOperation,
            RPNEvaluationError
        >.Success(RPNBinaryOperation.Addition())
    }
    if int32_values_are_equal(code, 45)
    {
        return Core.Result<
            RPNBinaryOperation,
            RPNEvaluationError
        >.Success(RPNBinaryOperation.Subtraction())
    }
    if int32_values_are_equal(code, 42)
    {
        return Core.Result<
            RPNBinaryOperation,
            RPNEvaluationError
        >.Success(RPNBinaryOperation.Multiplication())
    }
    if int32_values_are_equal(code, 47)
    {
        return Core.Result<
            RPNBinaryOperation,
            RPNEvaluationError
        >.Success(RPNBinaryOperation.Division())
    }
    if int32_values_are_equal(code, 37)
    {
        return Core.Result<
            RPNBinaryOperation,
            RPNEvaluationError
        >.Success(RPNBinaryOperation.Remainder())
    }
    return Core.Result<
        RPNBinaryOperation,
        RPNEvaluationError
    >.Failure(RPNEvaluationError.UnknownOperator(spelling: spelling))
}
```

### Proving Arithmetic Safe Before Execution

Each arithmetic helper establishes a range predicate using only comparisons and
operations whose own inputs are already known to be safe.
It returns `ArithmeticOverflow` without executing the requested operation when
that proof fails.
The final `+`, `-`, `*`, `/`, or `%` is therefore reached only for operands
inside the standard operation's non-trapping domain.

Dispatch stays separate from the proofs so that every spelling selects exactly
one arithmetic contract.

```lace
func get_checked_rpn_binary_result(
    operation: RPNBinaryOperation,
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    return match operation
    {
    case .Addition: get_checked_rpn_addition(left, right)
    case .Subtraction: get_checked_rpn_subtraction(left, right)
    case .Multiplication: get_checked_rpn_multiplication(left, right)
    case .Division: get_checked_rpn_division(left, right)
    case .Remainder: get_checked_rpn_remainder(left, right)
    }
}
```

For addition, a positive right operand bounds the left operand by
`Int32.max - right`; that threshold is representable.
A negative right operand analogously bounds the left operand below by
`Int32.min - right`.
Zero needs no threshold.

```lace
func get_checked_rpn_addition(
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    if 0 < right
    {
        let greatest_safe_left = 2147483647 - right
        if greatest_safe_left < left
        {
            return Core.Result<
                Int32,
                RPNEvaluationError
            >.Failure(RPNEvaluationError.ArithmeticOverflow())
        }
    }
    else
    {
        if right < 0
        {
            let least_safe_left = -2147483648 - right
            if left < least_safe_left
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(left + right)
}
```

Subtraction reverses the direction in which the right operand moves the result.
A positive right operand gives `Int32.min + right` as the least safe left
operand.
A negative right operand gives `Int32.max + right` as the greatest safe left
operand.
Both thresholds remain representable.

```lace
func get_checked_rpn_subtraction(
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    if 0 < right
    {
        let least_safe_left = -2147483648 + right
        if left < least_safe_left
        {
            return Core.Result<
                Int32,
                RPNEvaluationError
            >.Failure(RPNEvaluationError.ArithmeticOverflow())
        }
    }
    else
    {
        if right < 0
        {
            let greatest_safe_left = 2147483647 + right
            if greatest_safe_left < left
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(left - right)
}
```

Multiplication cannot take an absolute value because `abs(Int32.min)` is not
representable.
Instead, the signs select one of four quotient bounds.
Every denominator is nonzero in its branch; `Int32.min / positive` and
`Int32.max / negative` are themselves safe.
Truncation toward zero makes each quotient the nearest representable threshold
in the conservative direction required by that sign quadrant.

```lace
func get_checked_rpn_multiplication(
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    if int32_values_are_equal(left, 0)
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Success(0)
    }
    if int32_values_are_equal(right, 0)
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Success(0)
    }

    if 0 < left
    {
        if 0 < right
        {
            let greatest_safe_left: Int32 = 2147483647 / right
            if greatest_safe_left < left
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
        else
        {
            let least_safe_right: Int32 = -2147483648 / left
            if right < least_safe_right
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
    }
    else
    {
        if 0 < right
        {
            let least_safe_left: Int32 = -2147483648 / right
            if left < least_safe_left
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
        else
        {
            let least_safe_right: Int32 = 2147483647 / left
            if right < least_safe_right
            {
                return Core.Result<
                    Int32,
                    RPNEvaluationError
                >.Failure(RPNEvaluationError.ArithmeticOverflow())
            }
        }
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(left * right)
}
```

Division and remainder share two invalid-input classes.
A zero divisor is its own error.
The two's-complement `Int32.min` and `-1` pair is arithmetic overflow for both
operations, including remainder's mathematically zero result.
Only after excluding both cases may either standard operation execute.

```lace
func get_checked_rpn_division(
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    if int32_values_are_equal(right, 0)
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Failure(RPNEvaluationError.DivisionByZero())
    }
    if int32_values_are_equal(left, -2147483648)
    {
        if int32_values_are_equal(right, -1)
        {
            return Core.Result<
                Int32,
                RPNEvaluationError
            >.Failure(RPNEvaluationError.ArithmeticOverflow())
        }
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(left / right)
}

func get_checked_rpn_remainder(
    left: Int32,
    right: Int32
) -> Core.Result<Int32, RPNEvaluationError>
{
    if int32_values_are_equal(right, 0)
    {
        return Core.Result<
            Int32,
            RPNEvaluationError
        >.Failure(RPNEvaluationError.DivisionByZero())
    }
    if int32_values_are_equal(left, -2147483648)
    {
        if int32_values_are_equal(right, -1)
        {
            return Core.Result<
                Int32,
                RPNEvaluationError
            >.Failure(RPNEvaluationError.ArithmeticOverflow())
        }
    }
    return Core.Result<
        Int32,
        RPNEvaluationError
    >.Success(left % right)
}
```

## Formatting Complete Bounded Messages

The fixed-capacity RPN application presents successful calculations and every
public non-I/O failure through one bounded byte buffer.
Formatting is a pure transformation: it performs no write, depends on no
provider, and allocates no dynamic storage.
Transport can therefore treat the active byte prefix as an already-complete
message rather than interleaving presentation with fallible I/O.

Every public append operation is transactional.
It first proves that its complete message fits in the remaining capacity, then
and only then changes the destination.
Insufficient capacity reports one explicit error and preserves both the active
count and all 128 storage bytes; no prefix is ever truncated into the output.

### Presentation Vocabulary And Bounded Storage

Input collection owns detection of the 257th byte, but formatting accepts that
typed error without depending on collection or I/O.
The tokenizer and evaluator errors retain the typed boundaries established by
the preceding chapters.
Keeping those values typed until this presentation boundary prevents an
earlier phase from freezing human-readable text into its semantic contract.

```lace
enum RPNInputError
{
    case InputTooLong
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

The five entry points below are the complete pure formatting boundary.
Their error argument remains typed, so transport cannot confuse a presentation
failure with a provider failure.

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

### Preflighting Complete Messages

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

### Writing Proven-Fitting Fragments And Integers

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

## Collecting One Complete Input

Input collection owns the only distinction that the pure tokenizer cannot make:
an input of exactly 256 bytes is valid, while the next byte is an
`InputTooLong` error.
The strong POSIX read operation reports provider-sized `Int` counts, whereas
Array indexing and the pure pipeline use `Int32`.
Until the general checked conversion described outside the source exists, collection keeps
both counts and advances the logical count once for each confirmed byte.
The loop is bounded by 256, so that accounting cannot overflow.

```lace
struct RPNInput
{
    let storage: Array<256, Byte>
    let count: Int32
}

enum RPNInputCollectionError
{
    case InputTooLong
    case ReadFailure(POSIX.ReadFailure)
}

func account_for_collected_bytes(
    count: Int,
    adding_to logical_count: inout Int32
)
{
    var accounted_count: Int = 0
    while accounted_count < count
    {
        logical_count = logical_count + 1
        accounted_count = accounted_count + 1
    }
}

func completed_rpn_input(
    storage: Array<256, Byte>,
    count: Int32
) -> Core.Result<RPNInput, RPNInputCollectionError>
{
    return Core.Result<RPNInput, RPNInputCollectionError>.Success(
        RPNInput(storage: storage, count: count))
}

func collect_rpn_input(
) -> Core.Result<RPNInput, RPNInputCollectionError>
{
    var storage: Array<256, Byte> = [0; 256]
    var provider_count: Int = 0
    var logical_count: Int32 = 0

    // Every successful read publishes only its reported prefix. The next call
    // selects the untouched suffix of the original Array; the public wrapper
    // owns interruption retries and all provider-result validation.
    //
    while provider_count < 256
    {
        let remaining_count: Int = 256 - provider_count
        let result = unsafe POSIX.read_into<256>(
            from: 0,
            into: inout storage,
            starting_at: provider_count,
            count: remaining_count)
        match result
        {
        case .Failure(let failure):
            return Core.Result<
                RPNInput,
                RPNInputCollectionError
            >.Failure(RPNInputCollectionError.ReadFailure(failure))

        case .Success(let outcome):
            match outcome
            {
            case .EndOfInput:
                return completed_rpn_input(storage, logical_count)
            case .Read(let count):
                account_for_collected_bytes(
                    count,
                    adding_to: inout logical_count)
                provider_count = provider_count + count
            }
        }
    }

    // Reaching capacity is not itself an error. A distinct one-byte Array gives
    // the provider a valid destination for the single overflow probe without
    // granting any byte beyond the application's input storage.
    //
    var overflow_probe: Array<1, Byte> = [0]
    let probe = unsafe POSIX.read_into<1>(
        from: 0,
        into: inout overflow_probe,
        starting_at: 0,
        count: 1)
    return match probe
    {
    case .Failure(let failure):
        Core.Result<RPNInput, RPNInputCollectionError>.Failure(
            RPNInputCollectionError.ReadFailure(failure))
    case .Success(let outcome):
        match outcome
        {
        case .EndOfInput:
            completed_rpn_input(storage, logical_count)
        case .Read(_):
            Core.Result<RPNInput, RPNInputCollectionError>.Failure(
                RPNInputCollectionError.InputTooLong())
        }
    }
}
```

## Selecting One Typed Response

The pure pipeline preserves phase ownership instead of flattening every failure
into text.
A processing outcome is either the calculated value or the exact typed error
from the phase that rejected the input.
Only presentation chooses a stream and process status: results go to standard
output with status 0, while every non-provider failure goes to standard error
with status 1.

```lace
enum RPNProcessingOutcome
{
    case Success(value: Int32)
    case InputFailure(RPNInputError)
    case TokenizationFailure(RPNTokenizationError)
    case EvaluationFailure(RPNEvaluationError)
}

enum RPNOutputDestination
{
    case StandardOutput
    case StandardError
}

struct RPNApplicationOutput
{
    let bytes: RPNFormattedOutput
    let destination: RPNOutputDestination
    let status: Int32
}

func process_rpn_input(input: RPNInput) -> RPNProcessingOutcome
{
    let tokenization = tokenize_rpn_input(input.storage, input.count)
    return match tokenization
    {
    case .Failure(let error):
        RPNProcessingOutcome.TokenizationFailure(error)
    case .Success(let tokens):
        match evaluate_rpn_tokens(tokens)
        {
        case .Failure(let error):
            RPNProcessingOutcome.EvaluationFailure(error)
        case .Success(let value):
            RPNProcessingOutcome.Success(value: value)
        }
    }
}

func empty_rpn_formatted_output() -> RPNFormattedOutput
{
    return RPNFormattedOutput(storage: [0; 128], count: 0)
}

func completed_application_output(
    formatted: Core.Result<Unit, RPNFormattingError>,
    bytes: RPNFormattedOutput,
    destination: RPNOutputDestination,
    status: Int32
) -> Core.Result<RPNApplicationOutput, RPNFormattingError>
{
    return match formatted
    {
    case .Failure(let error):
        Core.Result<
            RPNApplicationOutput,
            RPNFormattingError
        >.Failure(error)
    case .Success(_):
        Core.Result<
            RPNApplicationOutput,
            RPNFormattingError
        >.Success(RPNApplicationOutput(
            bytes: bytes,
            destination: destination,
            status: status))
    }
}

func format_rpn_processing_outcome(
    outcome: RPNProcessingOutcome
) -> Core.Result<RPNApplicationOutput, RPNFormattingError>
{
    var bytes = empty_rpn_formatted_output()
    return match outcome
    {
    case .Success(let value):
        completed_application_output(
            append_rpn_result(value, to: inout bytes),
            bytes,
            RPNOutputDestination.StandardOutput(),
            0)
    case .InputFailure(let error):
        completed_application_output(
            append_rpn_input_error(error, to: inout bytes),
            bytes,
            RPNOutputDestination.StandardError(),
            1)
    case .TokenizationFailure(let error):
        completed_application_output(
            append_rpn_tokenization_error(error, to: inout bytes),
            bytes,
            RPNOutputDestination.StandardError(),
            1)
    case .EvaluationFailure(let error):
        completed_application_output(
            append_rpn_evaluation_error(error, to: inout bytes),
            bytes,
            RPNOutputDestination.StandardError(),
            1)
    }
}
```

## Transporting One Complete Message

A **provider diagnostic** explains one failure of the byte-transport boundary.
It deliberately omits numeric errno and partial-prefix details that the current
bounded formatter cannot observe without inventing another scalar conversion.
The typed POSIX failure remains available until this final presentation choice.

Transport calls only public `POSIX.write_all`.
A failed stdout response may have published a prefix, so the application makes
one best-effort diagnostic attempt on stderr.
A failed stderr response stops immediately with status 2; trying to diagnose
that diagnostic would recurse without improving the result.

```lace
enum RPNProviderDiagnostic
{
    case InputReadFailed
    case OutputWriteMadeNoProgress
    case OutputWriteFailed
}

func append_rpn_provider_diagnostic(
    diagnostic: RPNProviderDiagnostic,
    to output: inout RPNFormattedOutput
) -> Core.Result<Unit, RPNFormattingError>
{
    return match diagnostic
    {
    case .InputReadFailed:
        append_static_message(
            "error: input read failed\n",
            to: inout output)
    case .OutputWriteMadeNoProgress:
        append_static_message(
            "error: output write made no progress\n",
            to: inout output)
    case .OutputWriteFailed:
        append_static_message(
            "error: output write failed\n",
            to: inout output)
    }
}

func formatted_output_count_as_int(output: RPNFormattedOutput) -> Int
{
    var provider_count: Int = 0
    var logical_count: Int32 = 0
    while logical_count < output.count
    {
        provider_count = provider_count + 1
        logical_count = logical_count + 1
    }
    return provider_count
}

func write_rpn_formatted_output(
    output: RPNFormattedOutput,
    destination: RPNOutputDestination
) -> Core.Result<Unit, POSIX.WriteFailure>
{
    let count = formatted_output_count_as_int(output)
    return match destination
    {
    case .StandardOutput:
        unsafe POSIX.write_all<128>(
            to: 1,
            from: output.storage,
            starting_at: 0,
            count: count)
    case .StandardError:
        unsafe POSIX.write_all<128>(
            to: 2,
            from: output.storage,
            starting_at: 0,
            count: count)
    }
}

func write_provider_diagnostic_best_effort(
    diagnostic: RPNProviderDiagnostic
)
{
    var output = empty_rpn_formatted_output()
    let formatted = append_rpn_provider_diagnostic(
        diagnostic,
        to: inout output)
    match formatted
    {
    case .Failure(_): ()
    case .Success(_):
        attempt_provider_diagnostic_write(output)
    }
}

func attempt_provider_diagnostic_write(output: RPNFormattedOutput)
{
    let _ = write_rpn_formatted_output(
        output,
        RPNOutputDestination.StandardError())
}

func report_output_write_failure(
    failure: POSIX.WriteFailure
) -> Int32
{
    let diagnostic = match failure
    {
    case .ZeroProgress(_):
        RPNProviderDiagnostic.OutputWriteMadeNoProgress()
    case .System(_, _):
        RPNProviderDiagnostic.OutputWriteFailed()
    }
    write_provider_diagnostic_best_effort(diagnostic)
    return 2
}

func write_rpn_application_output(
    output: RPNApplicationOutput
) -> Int32
{
    let written = write_rpn_formatted_output(
        output.bytes,
        output.destination)
    return match written
    {
    case .Success(_): output.status
    case .Failure(let failure):
        match output.destination
        {
        case .StandardOutput:
            report_output_write_failure(failure)
        case .StandardError:
            2
        }
    }
}
```

## Running The Calculator

Input failures separate application policy from provider failure.
The 257th byte is formatted like another processing error and returns status 1.
A read failure attempts its one stable provider diagnostic and returns status 2
regardless of whether that diagnostic itself can be completed.

Every ordinary processing response is fully formatted before its first write.
The formatter's capacity error therefore leaves stdout untouched and follows
the same stderr/status-1 path as the other non-provider failures.

```lace
func finish_rpn_formatting_failure(error: RPNFormattingError) -> Int32
{
    var bytes = empty_rpn_formatted_output()
    let diagnostic = append_rpn_formatting_error(
        error,
        to: inout bytes)
    return match diagnostic
    {
    case .Failure(_): 1
    case .Success(_):
        write_rpn_application_output(RPNApplicationOutput(
            bytes: bytes,
            destination: RPNOutputDestination.StandardError(),
            status: 1))
    }
}

func finish_rpn_processing(outcome: RPNProcessingOutcome) -> Int32
{
    let formatted = format_rpn_processing_outcome(outcome)
    return match formatted
    {
    case .Success(let output):
        write_rpn_application_output(output)
    case .Failure(let error):
        finish_rpn_formatting_failure(error)
    }
}

func report_input_read_failure() -> Int32
{
    write_provider_diagnostic_best_effort(
        RPNProviderDiagnostic.InputReadFailed())
    return 2
}

func main() -> Int32
{
    let collected = collect_rpn_input()
    return match collected
    {
    case .Success(let input):
        finish_rpn_processing(process_rpn_input(input))
    case .Failure(let failure):
        match failure
        {
        case .InputTooLong:
            finish_rpn_processing(RPNProcessingOutcome.InputFailure(
                RPNInputError.InputTooLong()))
        case .ReadFailure(_):
            report_input_read_failure()
        }
    }
}
```

## The Fixed Boundary

This calculator demonstrates a complete application without pretending its
fixed capacities are general collection facilities.
A dynamic successor needs allocator-backed input and token storage, checked
`Int`/`Int32` conversion, richer text iteration, and a package build that
owns its environment profile and native inputs.
Those independent capabilities remain with later implementation, the dynamic-collection and
Unicode plans, and later implementation.
Splitting this module across interface and implementation documents additionally
depends on the package-aware logical-module work described outside the source, later implementation, and
later implementation; duplicating declarations across compiler inputs would not be an honest
substitute.
