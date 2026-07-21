// RUN: %{lace} compile %s --environment-profile %{profile} --emit lir | %{filecheck} %s

# Immutable Locals Follow Effective Scrap Order

The direct function body introduces an immutable local before expanding a
statement scrap. The scrap reads that local and introduces another alias, which
the direct body then reads after the reference. All three names must share the
same function-local SSA value even though semantic scope follows the effective
statement order assembled from two source regions.

```lace
func assembled(input: Int32) -> Int32
{
    let before = input
    <<middle>>
    let after = from_scrap
    return after
}
```

```lace
<<middle>>=
    let from_scrap = before
```

The aliases introduce no runtime operation, so the input parameter is the exact
value returned by the assembled body.

// CHECK-LABEL: function assembled(input: Int32) -> Int32
// CHECK-NEXT: block block<0>() [entry] [display: entry]
// CHECK-NEXT: return %0
// PROFILE: minimal-host-test
