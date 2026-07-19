# Generic Specialization

- **Type**: Executable

This program makes the native specialization boundary observable. The direct
call creates one specialization of `choose`; the call through `relay` forwards
its generic protocol evidence and value argument into a second specialization.
The process status comes from that forwarded compile-time value.

```lace
interface Marker {}

implement Marker for Int32 {}

func choose<T: Marker, N: Int32>(value: T) -> Int32
{
    let _ = value
    return N
}

func relay<U: Marker, M: Int32>(value: U) -> Int32
{
    return choose<U, M>(value)
}

func main() -> Int32
{
    let _ = choose<Int32, 3>(0)
    return relay<Int32, 7>(0)
}
```
