// PROFILE: hosted-native-test
// APPLIES: target-has-posix-abi
// REQUIRES: target=host
// REQUIRES: tool=c-compiler
// LINKER: host-c-compiler
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_FIXTURE_REAL=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: ""
// STDOUT: "0\n"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "ABCD"
// STDOUT: "4\n"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "A\u0000\u03bb\nBCDE"
// STDOUT: "9\n"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "0123456789"
// STDOUT: "10\n"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_COUNT_SHORT_SUCCESS=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: ""
// STDOUT: "6\n"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_COUNT_READ_ERROR=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 2 -- %{artifact}
// STDIN: ""
// STDOUT: ""
// STDERR: ""

# Buffered Byte Count

This application counts every byte read from standard input and writes the
non-negative decimal count plus one line feed. It uses one four-byte Array and
one fixed twelve-byte output value; neither input length nor presentation
causes dynamic allocation. NUL and each code unit of a UTF-8 spelling are
ordinary counted bytes.

The production-provider cases freeze empty, exact-boundary, multi-chunk, and
decimal-width-transition behavior. The deterministic provider forces
interrupted and short reads, an interrupted and short output write, and a read
error after three bytes have already been counted. The failed collection
produces no count text.

## Collection Outcome

The counter is deliberately `Int32` for this epoch. Each positive read is
accounted for one byte at a time, avoiding an unstated conversion from the
wrapper's target-width `Int` result. General checked boundary conversions are
separate work; checked `Int32` addition still prevents silent wrap here.

```lace
import C
import POSIX

enum BufferedByteCountOutcome
{
    case Complete(count: Int32)
    case ReadSystem(after: Int32, code: C.Int)
}

func count_standard_input_bytes() -> BufferedByteCountOutcome
{
    var buffer: Array<4, Byte> = [0; 4]
    var byte_count: Int32 = 0
    var reading = true

    while reading
    {
        let read_result = unsafe POSIX.read_into<4>(
            from: 0,
            into: inout buffer,
            starting_at: 0,
            count: 4)
        match read_result
        {
        case .Failure(let failure): match failure
            {
            case .System(let code):
                return BufferedByteCountOutcome.ReadSystem(
                    after: byte_count,
                    code: code)
            }
        case .Success(let outcome): match outcome
            {
            case .EndOfInput:
                reading = false
            case .Read(let count):
                var chunk_offset: Int32 = 0
                while chunk_offset < count
                {
                    byte_count = byte_count + 1
                    chunk_offset = chunk_offset + 1
                }
            }
        }
    }

    return BufferedByteCountOutcome.Complete(count: byte_count)
}
```

## Bounded Decimal Presentation

Any non-negative `Int32` needs at most ten decimal digits, so twelve bytes are
enough for the digits and trailing line feed. Formatting fills digit places
from right to left after determining the exact digit count. The active prefix
alone is passed to `write_all`; unused initialized capacity is not output.

```lace
struct DecimalCountLine
{
    let storage: Array<12, Byte>
    let count: Int32
}

func decimal_digit_byte(digit: Int32) -> Byte
{
    let digits: Array<10, Byte> = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
    return digits[digit]
}

func decimal_digit_count(value: Int32) -> Int32
{
    var digit_count: Int32 = 1
    var remaining = value
    while 9 < remaining
    {
        digit_count = digit_count + 1
        remaining = remaining / 10
    }
    return digit_count
}

func format_decimal_count_line(value: Int32) -> DecimalCountLine
{
    let digit_count = decimal_digit_count(value)
    var storage: Array<12, Byte> = [0; 12]
    storage[digit_count] = 10

    var remaining = value
    var position = digit_count - 1
    var writing_digits = true
    while writing_digits
    {
        let digit = remaining % 10
        storage[position] = decimal_digit_byte(digit)
        remaining = remaining / 10
        if remaining < 1
        {
            writing_digits = false
        }
        else
        {
            position = position - 1
        }
    }

    return DecimalCountLine(storage: storage, count: digit_count + 1)
}
```

## Process Policy

Read failure is status `2`; zero-progress and system output failures are `3`
and `4`. The error values remain typed through their owning boundary even
though this compact program deliberately emits no secondary diagnostic.

```lace
func write_byte_count(value: Int32) -> Int32
{
    let line = format_decimal_count_line(value)
    let write_result = unsafe POSIX.write_all<12>(
        to: 1,
        from: line.storage,
        starting_at: 0,
        count: line.count)
    return match write_result
    {
    case .Success(_): 0
    case .Failure(let failure): match failure
        {
        case .ZeroProgress(_): 3
        case .System(_, _): 4
        }
    }
}

func main() -> Int32
{
    let outcome = count_standard_input_bytes()
    return match outcome
    {
    case .Complete(let count): write_byte_count(count)
    case .ReadSystem(_, _): 2
    }
}
```
