# Hello

- **Type**: Executable

This smallest complete Lace program writes one static `String` to standard
output. The output path is nevertheless an ordinary library operation: the
program imports POSIX explicitly and supplies descriptor `1`, rather than
depending on a compiler intrinsic, an ambient stream, or C-string conversion.
On success it writes exactly `Hello, world!` followed by one newline, writes
nothing to standard error, and returns process status `0`.

```lace
import POSIX

func main() -> Int32
{
    <<write the greeting to standard output>>
}
```

## Writing the Greeting

`POSIX.write_all` validates the selected UTF-8 code-unit region and keeps
calling the environment's one-shot provider until the whole `String` has been
written. The provider boundary is unsafe because the native implementation
must honor Lace's temporary byte-region capability; the static `String`
itself remains an ordinary length-bearing Lace value.

The process reports success only after the complete greeting has been written.
Any typed write failure maps to status `1`, while the provider's diagnostic
details remain available in the matched failure value for a larger program to
handle more precisely.

```lace
<<write the greeting to standard output>>=
    let greeting = "Hello, world!\n"
    let result = unsafe POSIX.write_all(
        to: 1,
        from: greeting,
        starting_at: 0,
        count: Core.utf8_code_unit_count(of: greeting))
    return match result
    {
    case .Success(_): 0
    case .Failure(_): 1
    }
```
