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
// STDOUT: ""
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "ABCD"
// STDOUT: "ABCD"
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: "A\u0000\u03bb\nBCDE"
// STDOUT: "A\u0000\u03bb\nBCDE"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_ECHO_SHORT_SUCCESS=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 0 -- %{artifact}
// STDIN: ""
// STDOUT: "A\u0000BC"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_ECHO_READ_ERROR=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 2 -- %{artifact}
// STDIN: ""
// STDOUT: "xy"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_ECHO_WRITE_ZERO=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 3 -- %{artifact}
// STDIN: ""
// STDOUT: "ABCDWX"
// STDERR: ""
// RUN: %{c-compiler} -std=c11 -Wall -Wextra -Werror -pedantic -DLACE_ECHO_WRITE_SYSTEM=1 -c %{c-source} -o %{aux-object}
// STDOUT: ""
// STDERR: ""
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact} --native-input %{aux-object-input} --native-input dynamic-library=c
// STDOUT: ""
// STDERR: ""
// RUN: exit 4 -- %{artifact}
// STDIN: ""
// STDOUT: "ABCDQ"
// STDERR: ""

# Buffered Echo

This application copies standard input to standard output through one reusable
four-byte Array. It owns chunk sequencing and process policy, while the public
POSIX wrappers retain all provider mechanics: `read_into` retries interruption
and publishes at most one positive transfer, and `write_all` advances across
short writes until the selected chunk is complete or a typed failure occurs.

The black-box scenarios build the same program over two providers. The
production provider proves empty, exact-boundary, embedded-NUL, UTF-8, and
multi-chunk streams against the host's audited POSIX ABI. Deterministic
providers then force interruption, short progress, and each failure after an
already-completed prefix. Every native build supplies the provider object
before `dynamic-library=c`; importing POSIX never adds an ambient link input.

## Global Transfer Outcomes

A provider failure is not collapsed into one generic application error. The
outcome retains the prefix that was confirmed before the failure and, for a
system failure, the provider's captured error code. A write failure reports
both earlier complete chunks and the prefix completed by the failing
`write_all` call.

```lace
import C
import POSIX

enum BufferedEchoOutcome
{
    case Complete(count: Int)
    case ReadSystem(after: Int, code: C.Int)
    case WriteZeroProgress(after: Int)
    case WriteSystem(after: Int, code: C.Int)
}
```

## Copying Complete Chunks

The four-byte capacity is a property of this application, not of POSIX. A
successful read exposes exactly the initialized prefix of the buffer. Echo
selects only that prefix for writing and does not give inactive bytes meaning.

Checked Lace `Int` addition rebases wrapper-local write progress onto the
application's global completed prefix. Consequently a reported prefix cannot
silently wrap even though this deliberately small program has no dynamic
storage or arbitrary-precision counter.

```lace
func echo_standard_input() -> BufferedEchoOutcome
{
    var buffer: Array<4, Byte> = [0; 4]
    var completed_count: Int = 0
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
                return BufferedEchoOutcome.ReadSystem(
                    after: completed_count,
                    code: code)
            }
        case .Success(let outcome): match outcome
            {
            case .EndOfInput:
                reading = false
            case .Read(let count):
                let write_result = unsafe POSIX.write_all<4>(
                    to: 1,
                    from: buffer,
                    starting_at: 0,
                    count: count)
                match write_result
                {
                case .Success(_):
                    completed_count = completed_count + count
                case .Failure(let failure): match failure
                    {
                    case .ZeroProgress(let chunk_prefix):
                        return BufferedEchoOutcome.WriteZeroProgress(
                            after: completed_count + chunk_prefix)
                    case .System(let chunk_prefix, let code):
                        return BufferedEchoOutcome.WriteSystem(
                            after: completed_count + chunk_prefix,
                            code: code)
                    }
                }
            }
        }
    }

    return BufferedEchoOutcome.Complete(count: completed_count)
}
```

## Process Policy

The process status distinguishes a read failure, zero-progress write, and
system write failure. This smallest executable has no diagnostic presentation
layer, so it writes no speculative error text and merely preserves the richer
typed outcome until this final boundary.

```lace
func main() -> Int32
{
    let outcome = echo_standard_input()
    return match outcome
    {
    case .Complete(_): 0
    case .ReadSystem(_, _): 2
    case .WriteZeroProgress(_): 3
    case .WriteSystem(_, _): 4
    }
}
```
