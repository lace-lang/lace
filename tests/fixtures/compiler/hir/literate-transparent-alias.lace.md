// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s

# A Literate Transparent Alias

The public name may be explained before its backing type is written.

```lace
alias PublicNumber = BackingNumber
```

Code can use the transparent alias in a later module chunk.

```lace
func accept(value: PublicNumber) -> PublicNumber
{
    return 0
}
```

The final declaration completes the forward alias chain in the document's
shared unordered declaration scope.

```lace
alias BackingNumber = Int32
```

// CHECK: function accept(value: Int32) -> Int32
// CHECK: integer 0 : Int32
// PROFILE: minimal-host-test
