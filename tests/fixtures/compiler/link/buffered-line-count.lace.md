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
// STDOUT: "0\n"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "A\n\u0000\n\u03bb\nlast"
// STDOUT: "3\n"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "\n\n\n\n\n\n\n\n\n\n"
// STDOUT: "10\n"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_LINE_COUNT_SHORT_SUCCESS=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: ""
// STDOUT: "3\n"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_LINE_COUNT_READ_ERROR=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 2 -- %{artifact}
// STDIN: ""
// STDOUT: ""
// STDERR: ""

# Buffered Line-Feed Count

This application defines a line as one byte with value `0x0A`. It counts those
bytes in standard input and writes the non-negative decimal count followed by
one line feed. NUL is data, UTF-8 code units are data, and an unterminated final
byte run does not invent a line.

One four-byte input Array makes chunk boundaries intentionally frequent. Real
provider cases cover no input, one exact chunk without a line feed, a
multi-chunk stream containing NUL, UTF-8, three line feeds, and an unterminated
tail, plus the decimal transition to ten line feeds. Deterministic cases force
interrupted and short I/O plus a read error after a prefix containing one
already-counted line feed.

## Counting Exact Line-Feed Bytes

The typed outcome preserves the count accumulated before a system error and
the captured provider code. As in the byte-count program, per-byte `Int32`
accounting avoids inventing an unchecked target-width conversion while checked
addition prevents silent wrap.

```lace
import C
import POSIX

enum BufferedLineCountOutcome
{
    case Complete(count: Int32)
    case ReadSystem(after: Int32, code: C.Int)
}

func int32_values_are_equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func is_line_feed(byte: Byte) -> Bool
{
    return int32_values_are_equal(Core.int32(byte), 10)
}

func count_standard_input_line_feeds() -> BufferedLineCountOutcome
{
    var buffer: Array<4, Byte> = [0; 4]
    var line_count: Int32 = 0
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
                return BufferedLineCountOutcome.ReadSystem(
                    after: line_count,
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
                    if is_line_feed(buffer[chunk_offset])
                    {
                        line_count = line_count + 1
                    }
                    chunk_offset = chunk_offset + 1
                }
            }
        }
    }

    return BufferedLineCountOutcome.Complete(count: line_count)
}
```

## Formatting A Bounded Count

The fixed twelve-byte result holds every non-negative `Int32` decimal spelling
and its terminator. The writer first fixes the digit count, then fills the
digits from right to left. Only the resulting active prefix crosses the public
POSIX write boundary.

```lace
struct DecimalLineCount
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

func format_decimal_line_count(value: Int32) -> DecimalLineCount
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

    return DecimalLineCount(storage: storage, count: digit_count + 1)
}
```

## Process Policy

Status `2` denotes collection failure. Output zero progress and system failure
map to `3` and `4`. No error path recursively attempts a diagnostic write.

```lace
func write_line_count(value: Int32) -> Int32
{
    let line = format_decimal_line_count(value)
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
    let outcome = count_standard_input_line_feeds()
    return match outcome
    {
    case .Complete(let count): write_line_count(count)
    case .ReadSystem(_, _): 2
    }
}
```
