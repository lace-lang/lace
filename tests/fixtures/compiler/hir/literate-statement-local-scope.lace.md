// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s

# Locals Follow Effective Statement Order

Direct source establishes the first local before a sole scrap definition.
The definition can read that local and publishes its own local to the direct
source that follows the reference.

```lace
func assembled(input: Int32) -> Int32
{
    let direct = input
    <<sole middle>>
    let between = from_nested
    <<appended middle>>
    let after = from_second_append
    return after
}
```

```lace
<<sole middle>>=
    let from_sole = direct
    <<nested middle>>
```

Nested references are spliced at their own position and keep using the same
sequential environment.

```lace
<<nested middle>>=
    let from_nested = from_sole
```

Appending definitions contribute statements in their definition order. The
second definition can therefore read a local introduced by the first.

```lace
<<appended middle>>+=
    let from_first_append = between
```

```lace
<<appended middle>>+=
    let from_second_append = from_first_append
```

// CHECK-LABEL: function assembled(input: Int32) -> Int32
// CHECK-NEXT: block
// CHECK-NEXT: let direct local#0 : Int32
// CHECK-NEXT: parameter input : Int32
// CHECK-NEXT: statement scrap `sole middle`
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let from_sole local#1 : Int32
// CHECK-NEXT: read local#0 : Int32
// CHECK-NEXT: statement scrap `nested middle`
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let from_nested local#2 : Int32
// CHECK-NEXT: read local#1 : Int32
// CHECK-NEXT: let between local#3 : Int32
// CHECK-NEXT: read local#2 : Int32
// CHECK-NEXT: statement scrap `appended middle`
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let from_first_append local#4 : Int32
// CHECK-NEXT: read local#3 : Int32
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let from_second_append local#5 : Int32
// CHECK-NEXT: read local#4 : Int32
// CHECK-NEXT: let after local#6 : Int32
// CHECK-NEXT: read local#5 : Int32
// CHECK-NEXT: return
// CHECK-NEXT: coercion identity : Int32
// CHECK-NEXT: read local#6 : Int32
// PROFILE: minimal-host-test
