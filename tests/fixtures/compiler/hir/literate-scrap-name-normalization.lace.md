// RUN: %{lace} compile %s --environment-profile %{profile} --emit hir | %{filecheck} %s

# Scrap Names Match After Normalization

A scrap reference and a definition name the same scrap when their names contain
the same words in the same order, ignoring ASCII case and the spaces and
horizontal tabs around and between the words.

```lace
func assembled(input: Int32) -> Int32
{
    <<read value>>
    <<Collect Parts>>
    return total
}
```

The sole definition of the first scrap capitalizes its words and widens the
gap between them.

```lace
<<Read   Value>>=
    let first = input
```

Appending definitions spelled in different ways contribute to the same
reference in definition order, so the second definition can read the local
introduced by the first.

```lace
<<collect parts>>+=
    let second = first
```

```lace
<<COLLECT  PARTS>>+=
    let total = second
```

// CHECK-LABEL: function assembled(input: Int32) -> Int32
// CHECK-NEXT: block
// CHECK-NEXT: statement scrap `read value`
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let first local#0 : Int32
// CHECK-NEXT: parameter input : Int32
// CHECK-NEXT: statement scrap `Collect Parts`
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let second local#1 : Int32
// CHECK-NEXT: read local#0 : Int32
// CHECK-NEXT: definition body
// CHECK-NEXT: block
// CHECK-NEXT: let total local#2 : Int32
// CHECK-NEXT: read local#1 : Int32
// CHECK-NEXT: return
// PROFILE: minimal-host-test
