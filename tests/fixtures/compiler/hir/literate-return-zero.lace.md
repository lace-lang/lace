// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s

# Hello

```lace
func main() -> Int32
{
    return 0
}
```

// CHECK-LABEL: module
// CHECK-NEXT: function main -> Int32
// CHECK-NEXT: block
// CHECK-NEXT: return
// CHECK-NEXT: integer 0 : Int32
// CHECK-NOT: unsupported
// PROFILE: minimal-host-test
