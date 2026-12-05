// RUN: not %{lace} compile %s --environment-profile %{profile} --emit hir 2>&1 | %{filecheck} %s

# Equivalent Scrap References Are Duplicates

Both functions reference a scrap whose name normalizes to `read value`. The
second reference therefore duplicates the first, even though the two are
spelled differently and each has an appending definition spelled exactly like
it.

```lace
func first() -> Int32
{
    <<read value>>
}

func second() -> Int32
{
    <<Read   Value>>
}
```

```lace
<<read value>>+=
    return 0
```

```lace
<<Read   Value>>+=
    return 1
```

The diagnostic names the shared scrap and quotes the spelling written at each
location. It is the only error: both definitions match the first reference, so
no definition is missing or unreferenced.

// CHECK-NOT: error:
// CHECK: error: duplicate scrap reference `read value`
// CHECK-NEXT: literate-duplicate-normalized-scrap-reference.lace.md:18:5: duplicate reference spelled `Read   Value`
// CHECK-NEXT: literate-duplicate-normalized-scrap-reference.lace.md:13:5: first reference spelled `read value`
// CHECK-NOT: error:
// PROFILE: minimal-host-test
