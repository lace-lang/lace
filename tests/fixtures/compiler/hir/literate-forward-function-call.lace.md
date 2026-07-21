// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s

# A Literate Forward Call

```lace
func main() -> Int32
{
    return helper()
}

<<helper declaration>>
```

The helper may be explained after its use without changing declaration lookup.

```lace
<<helper declaration>>=
func helper() -> Int32
{
    return 42
}
```

// CHECK-LABEL: module
// CHECK: function main -> Int32
// CHECK: call helper : Int32
// CHECK: function helper -> Int32
// CHECK: integer 42 : Int32
// PROFILE: minimal-host-test
