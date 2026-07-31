// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 0 -- %{artifact}

# Fixed-Capacity RPN Evaluation

The fixed-capacity RPN application separates pure evaluation from tokenization,
input collection, output formatting, and I/O.
Its evaluator consumes the tokenizer's logical token sequence from left to
right and returns either one `Int32` result or one explicit evaluation error.
This fixture repeats that shared boundary vocabulary because compiler fixtures
are standalone programs.
It neither scans input bytes nor parses integer spellings; its only byte-level
decision classifies the spelling already retained by an operator token.

The operand stack is an `Array<32, Int32>` plus the number of active elements.
Only the active prefix belongs to the abstract stack.
Removing two operands and pushing one result therefore overwrites the former
left-operand slot and decreases the active count by one.
Inactive elements have no semantic meaning, and the evaluator never exposes
their storage or its address.

## Tokens, Results, And Evaluation Failures

An integer token pushes its value.
An operator token names one of five binary operations by its original byte.
The evaluator rejects another punctuation byte before asking whether the
current stack has enough operands, because an unknown operation is not made
meaningful by the surrounding stack state.

```lace
enum RPNToken
{
    case Integer(value: Int32)
    case Operator(spelling: Byte)
}

struct RPNTokenSequence
{
    let storage: Array<128, RPNToken>
    let count: Int32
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

## Classifying Operator Tokens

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

## Proving Arithmetic Safe Before Execution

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

## Observable Contract

The executable oracle observes only the public token, sequence, result, and
error vocabulary.
Short predicates keep the scenarios declarative and ensure an error case
cannot accidentally pass by returning a different failure.

```lace
func int32_values_are_equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func bytes_are_equal(left: Byte, right: Byte) -> Bool
{
    return int32_values_are_equal(Core.int32(left), Core.int32(right))
}

func token_sequence_with_prefix<N: Int>(
    prefix: Array<N, RPNToken>
) -> RPNTokenSequence
{
    var storage: Array<128, RPNToken> =
        [RPNToken.Integer(value: 0); 128]
    var index: Int32 = 0
    while index < prefix.count
    {
        storage[index] = prefix[index]
        index = index + 1
    }
    return RPNTokenSequence(storage: storage, count: index)
}

func evaluation_succeeds_with(
    result: Core.Result<Int32, RPNEvaluationError>,
    expected: Int32
) -> Bool
{
    return match result
    {
    case .Success(let value): int32_values_are_equal(value, expected)
    case .Failure(_): false
    }
}

func evaluation_is_stack_underflow(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: true
        case .StackOverflow: false
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: false
        case .DivisionByZero: false
        case .IncompleteExpression: false
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_stack_overflow(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: true
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: false
        case .DivisionByZero: false
        case .IncompleteExpression: false
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_unknown_operator(
    result: Core.Result<Int32, RPNEvaluationError>,
    expected: Byte
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: false
        case .UnknownOperator(let spelling):
            bytes_are_equal(spelling, expected)
        case .ArithmeticOverflow: false
        case .DivisionByZero: false
        case .IncompleteExpression: false
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_arithmetic_overflow(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: false
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: true
        case .DivisionByZero: false
        case .IncompleteExpression: false
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_division_by_zero(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: false
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: false
        case .DivisionByZero: true
        case .IncompleteExpression: false
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_incomplete_expression(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: false
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: false
        case .DivisionByZero: false
        case .IncompleteExpression: true
        case .ExtraOperands: false
        }
    }
}

func evaluation_is_extra_operands(
    result: Core.Result<Int32, RPNEvaluationError>
) -> Bool
{
    return match result
    {
    case .Success(_): false
    case .Failure(let error):
        match error
        {
        case .StackUnderflow: false
        case .StackOverflow: false
        case .UnknownOperator(_): false
        case .ArithmeticOverflow: false
        case .DivisionByZero: false
        case .IncompleteExpression: false
        case .ExtraOperands: true
        }
    }
}
```

## Successful Evaluation Matrix

The first group covers all five operations and makes operand order observable
for subtraction, division, and remainder.
The second covers every sign combination for division and remainder.
These cases establish truncation toward zero and the dividend-sign remainder
rule rather than merely observing positive host arithmetic.

```lace
func every_operator_preserves_operand_order() -> Bool
{
    let addition = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 2),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(addition), 5) {} else
    {
        return false
    }

    let subtraction = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 20),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 45)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(subtraction), 17) {} else
    {
        return false
    }

    let multiplication = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -4),
        RPNToken.Integer(value: 6),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(multiplication), -24) {} else
    {
        return false
    }

    let division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 20),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(division), 6) {} else
    {
        return false
    }

    let remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 20),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 37)
    ])
    return evaluation_succeeds_with(evaluate_rpn_tokens(remainder), 2)
}

func signed_division_and_remainder_follow_contract() -> Bool
{
    let positive_negative_division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 7),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(positive_negative_division),
        -2
    ) {} else
    {
        return false
    }

    let negative_positive_division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -7),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_positive_division),
        -2
    ) {} else
    {
        return false
    }

    let negative_negative_division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -7),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_negative_division),
        2
    ) {} else
    {
        return false
    }

    let positive_negative_remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 7),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 37)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(positive_negative_remainder),
        1
    ) {} else
    {
        return false
    }

    let negative_positive_remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -7),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 37)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_positive_remainder),
        -1
    ) {} else
    {
        return false
    }

    let negative_negative_remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -7),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 37)
    ])
    return evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_negative_remainder),
        -1)
}
```

RPN evaluation is one left-to-right state transition per token.
The next group distinguishes that behavior from accidental infix association
and proves that later operators consume earlier intermediate results in the
required right-then-left order.

```lace
func evaluation_is_left_to_right_and_stack_based() -> Bool
{
    let sequential = token_sequence_with_prefix<5>([
        RPNToken.Integer(value: 20),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 45),
        RPNToken.Integer(value: 4),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(sequential), 68) {} else
    {
        return false
    }

    let nested = token_sequence_with_prefix<5>([
        RPNToken.Integer(value: 1),
        RPNToken.Integer(value: 2),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 42),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(nested), 7) {} else
    {
        return false
    }

    let single = token_sequence_with_prefix<1>([
        RPNToken.Integer(value: -2147483648)
    ])
    return evaluation_succeeds_with(evaluate_rpn_tokens(single), -2147483648)
}
```

## Checked Arithmetic Boundaries

The accepted neighbors around each `Int32` boundary prove that preflight does
not conservatively reject valid arithmetic.
Addition and subtraction reach both limits through nonzero movements.
Multiplication covers all four nonzero sign quadrants, the largest square below
the positive limit, and both operand positions for zero.
Division and remainder cover both the valid `Int32.min / -2` pair and the
largest negative dividend for which divisor `-1` remains valid, immediately
beside the exceptional `Int32.min / -1` pair.

```lace
func adjacent_arithmetic_boundaries_succeed() -> Bool
{
    let maximum_addition = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 2147483646),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(maximum_addition),
        2147483647
    ) {} else
    {
        return false
    }

    let minimum_addition = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483647),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(minimum_addition),
        -2147483648
    ) {} else
    {
        return false
    }

    let maximum_subtraction = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 2147483646),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 45)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(maximum_subtraction),
        2147483647
    ) {} else
    {
        return false
    }

    let minimum_subtraction = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483647),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 45)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(minimum_subtraction),
        -2147483648
    ) {} else
    {
        return false
    }

    let positive_negative_minimum = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 1073741824),
        RPNToken.Integer(value: -2),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(positive_negative_minimum),
        -2147483648
    ) {} else
    {
        return false
    }

    let negative_positive_minimum = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_positive_minimum),
        -2147483648
    ) {} else
    {
        return false
    }

    let negative_negative_maximum = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483647),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(negative_negative_maximum),
        2147483647
    ) {} else
    {
        return false
    }

    let zero_left_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 0),
        RPNToken.Integer(value: -2147483648),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(zero_left_product),
        0
    ) {} else
    {
        return false
    }

    let zero_right_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 0),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(zero_right_product),
        0
    ) {} else
    {
        return false
    }

    let neighboring_dividend_division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483647),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(neighboring_dividend_division),
        2147483647
    ) {} else
    {
        return false
    }

    let neighboring_dividend_remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483647),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 37)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(neighboring_dividend_remainder),
        0
    ) {} else
    {
        return false
    }

    let neighboring_divisor_division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: -2),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(neighboring_divisor_division),
        1073741824
    ) {} else
    {
        return false
    }

    let neighboring_divisor_remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: -2),
        RPNToken.Operator(spelling: 37)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(neighboring_divisor_remainder),
        0
    ) {} else
    {
        return false
    }

    let largest_safe_square = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 46340),
        RPNToken.Integer(value: 46340),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(largest_safe_square),
        2147395600
    ) {} else
    {
        return false
    }

    let minimum_divided_by_one = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_succeeds_with(
        evaluate_rpn_tokens(minimum_divided_by_one),
        -2147483648
    ) {} else
    {
        return false
    }

    let minimum_remainder_one = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 37)
    ])
    return evaluation_succeeds_with(
        evaluate_rpn_tokens(minimum_remainder_one),
        0)
}
```

Every invalid arithmetic pair below would trap if executed through the
standard operation directly.
Observing `ArithmeticOverflow` from all cases therefore proves both the error
classification and the absence of speculative invalid arithmetic.
Addition and subtraction cover each range direction; multiplication covers all
four nonzero sign quadrants; division and remainder each cover their shared
minimum-over-`-1` exceptional pair.

```lace
func every_arithmetic_overflow_class_is_reported() -> Bool
{
    let add_above = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 2147483647),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(add_above)
    ) {} else
    {
        return false
    }

    let add_below = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 43)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(add_below)
    ) {} else
    {
        return false
    }

    let subtract_above = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 2147483647),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 45)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(subtract_above)
    ) {} else
    {
        return false
    }

    let subtract_below = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 1),
        RPNToken.Operator(spelling: 45)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(subtract_below)
    ) {} else
    {
        return false
    }

    let positive_positive_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 1073741824),
        RPNToken.Integer(value: 2),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(positive_positive_product)
    ) {} else
    {
        return false
    }

    let positive_negative_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 1073741824),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(positive_negative_product)
    ) {} else
    {
        return false
    }

    let negative_positive_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -1073741824),
        RPNToken.Integer(value: 3),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(negative_positive_product)
    ) {} else
    {
        return false
    }

    let negative_negative_product = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -1073741824),
        RPNToken.Integer(value: -3),
        RPNToken.Operator(spelling: 42)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(negative_negative_product)
    ) {} else
    {
        return false
    }

    let division_overflow = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(division_overflow)
    ) {} else
    {
        return false
    }

    let remainder_overflow = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: -1),
        RPNToken.Operator(spelling: 37)
    ])
    return evaluation_is_arithmetic_overflow(
        evaluate_rpn_tokens(remainder_overflow))
}
```

Zero is one invalid-divisor class tested through both division and remainder.
Its `DivisionByZero` result does not depend on the dividend and is not collapsed
into arithmetic overflow.

```lace
func zero_divisor_has_its_own_error_for_both_operations() -> Bool
{
    let division = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: -2147483648),
        RPNToken.Integer(value: 0),
        RPNToken.Operator(spelling: 47)
    ])
    if evaluation_is_division_by_zero(
        evaluate_rpn_tokens(division)
    ) {} else
    {
        return false
    }

    let remainder = token_sequence_with_prefix<3>([
        RPNToken.Integer(value: 0),
        RPNToken.Integer(value: 0),
        RPNToken.Operator(spelling: 37)
    ])
    return evaluation_is_division_by_zero(evaluate_rpn_tokens(remainder))
}
```

## Stack And Expression Shape

A recognized binary operation needs exactly two currently live operands.
No-token input reaches the separate end-of-expression rule instead.
The unknown-operator matrix deliberately supplies no operands: if all 27
unsupported punctuation bytes retain their spelling, classification must
precede the underflow check.

```lace
func supported_operators_without_two_operands_underflow() -> Bool
{
    let operators: Array<5, Byte> = [43, 45, 42, 47, 37]
    var index: Int32 = 0
    while index < operators.count
    {
        let no_operands = token_sequence_with_prefix<1>([
            RPNToken.Operator(spelling: operators[index])
        ])
        if evaluation_is_stack_underflow(
            evaluate_rpn_tokens(no_operands)
        ) {} else
        {
            return false
        }

        let one_operand = token_sequence_with_prefix<2>([
            RPNToken.Integer(value: 1),
            RPNToken.Operator(spelling: operators[index])
        ])
        if evaluation_is_stack_underflow(
            evaluate_rpn_tokens(one_operand)
        ) {} else
        {
            return false
        }
        index = index + 1
    }
    return true
}

func every_other_ascii_punctuation_is_unknown() -> Bool
{
    let unsupported: Array<27, Byte> = [
        33, 34, 35, 36, 38, 39, 40, 41,
        44, 46,
        58, 59, 60, 61, 62, 63, 64,
        91, 92, 93, 94, 95, 96,
        123, 124, 125, 126
    ]
    var index: Int32 = 0
    while index < unsupported.count
    {
        var storage: Array<128, RPNToken> =
            [RPNToken.Integer(value: 0); 128]
        storage[0] = RPNToken.Operator(spelling: unsupported[index])
        let sequence = RPNTokenSequence(storage: storage, count: 1)
        if evaluation_is_unknown_operator(
            evaluate_rpn_tokens(sequence),
            unsupported[index]
        ) {} else
        {
            return false
        }
        index = index + 1
    }
    return true
}
```

Thirty-two live operands fill the stack exactly.
They can all be reduced and another operand can then be pushed, proving that
capacity applies to the active stack rather than the total number of integer
tokens seen.
In contrast, a 33rd consecutive push is rejected before any out-of-range Array
index can execute.

```lace
func exact_stack_capacity_can_reduce_and_refill() -> Bool
{
    var storage: Array<128, RPNToken> =
        [RPNToken.Integer(value: 1); 128]
    var operator_index: Int32 = 32
    while operator_index < 63
    {
        storage[operator_index] = RPNToken.Operator(spelling: 43)
        operator_index = operator_index + 1
    }
    storage[63] = RPNToken.Integer(value: 10)
    storage[64] = RPNToken.Operator(spelling: 43)
    let sequence = RPNTokenSequence(storage: storage, count: 65)
    return evaluation_succeeds_with(evaluate_rpn_tokens(sequence), 42)
}

func thirty_third_live_operand_overflows() -> Bool
{
    let storage: Array<128, RPNToken> =
        [RPNToken.Integer(value: 1); 128]
    let sequence = RPNTokenSequence(storage: storage, count: 33)
    return evaluation_is_stack_overflow(evaluate_rpn_tokens(sequence))
}
```

The end-of-expression checks distinguish all three possible active counts.
An empty logical sequence ignores hostile inactive storage and reports an
incomplete expression.
One operand is the result.
Two or more operands are extra operands rather than an implicit choice of one
stack element.

```lace
func empty_and_extra_expression_endings_are_distinct() -> Bool
{
    let hostile_storage: Array<128, RPNToken> =
        [RPNToken.Operator(spelling: 63); 128]
    let empty = RPNTokenSequence(storage: hostile_storage, count: 0)
    if evaluation_is_incomplete_expression(
        evaluate_rpn_tokens(empty)
    ) {} else
    {
        return false
    }

    let complete = token_sequence_with_prefix<1>([
        RPNToken.Integer(value: 99)
    ])
    if evaluation_succeeds_with(evaluate_rpn_tokens(complete), 99) {} else
    {
        return false
    }

    let extra = token_sequence_with_prefix<2>([
        RPNToken.Integer(value: 1),
        RPNToken.Integer(value: 2)
    ])
    if evaluation_is_extra_operands(evaluate_rpn_tokens(extra)) {} else
    {
        return false
    }

    let many_extra_storage: Array<128, RPNToken> =
        [RPNToken.Integer(value: 1); 128]
    let many_extra = RPNTokenSequence(
        storage: many_extra_storage,
        count: 32)
    return evaluation_is_extra_operands(evaluate_rpn_tokens(many_extra))
}
```

`main` gives every contract group a distinct process result.
The unchanged fixture therefore fails against an incomplete evaluator and
identifies the first broken behavioral group without exposing implementation
helpers as a test API.

```lace
func main() -> Int32
{
    if every_operator_preserves_operand_order() {} else { return 1 }
    if signed_division_and_remainder_follow_contract() {} else { return 2 }
    if evaluation_is_left_to_right_and_stack_based() {} else { return 3 }
    if adjacent_arithmetic_boundaries_succeed() {} else { return 4 }
    if every_arithmetic_overflow_class_is_reported() {} else { return 5 }
    if zero_divisor_has_its_own_error_for_both_operations() {} else { return 6 }
    if supported_operators_without_two_operands_underflow() {} else { return 7 }
    if every_other_ascii_punctuation_is_unknown() {} else { return 8 }
    if exact_stack_capacity_can_reduce_and_refill() {} else { return 9 }
    if thirty_third_live_operand_overflows() {} else { return 10 }
    if empty_and_extra_expression_endings_are_distinct() {} else { return 11 }
    return 0
}
```
