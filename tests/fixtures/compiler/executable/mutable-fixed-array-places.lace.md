// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 0 -- %{artifact}

# Mutable Fixed-Array Places

Fixed arrays are values, but an element selected from writable storage is also
a writable place. This executable exercises that distinction through ordinary
procedural code rather than depending on the compiler's private aggregate
layout.

## Traversing a Value

The loop reads each element through a dynamic index. Its `Int32` induction
variable is contextually widened to the target-selected `Int` required by
fixed-Array indexing.

```lace
func sum(values: Array<4, Int32>) -> Int32
{
    var index: Int32 = 0
    var result: Int32 = 0
    while index < 4
    {
        result = result + values[index]
        index = index + 1
    }
    return result
}
```

## A Bounded Stack

This deliberately small stack keeps its cardinality as `Int32`. Both `push`
and `pop` therefore prove that the same widening used by reads also applies
while a dynamic index designates a writable element. The count changes only
after the selected operation has completed.

```lace
struct SmallStack
{
    var storage: Array<3, Int32>
    var count: Int32
}

func push(stack: inout SmallStack, value: Int32)
{
    stack.storage[stack.count] = value
    stack.count = stack.count + 1
}

func pop(stack: inout SmallStack) -> Int32
{
    stack.count = stack.count - 1
    return stack.storage[stack.count]
}
```

## Exclusive Element Operations

An Array place is a root plus a projection path. Unequal known indices under
one common Array prove spatial disjointness, even when the element type is
`Unit` and both logical places may have the same physical address. Once a call
returns, its exclusive interval has ended and the same place may be borrowed
again.

```lace
func swap<Value>(left: inout Value, right: inout Value)
{
    let temporary = left
    left = right
    right = temporary
}

func increment(value: inout Int32)
{
    value = value + 1
}

func mutate_and_return(other: inout Int32) -> Int32
{
    other = 47
    return 43
}
```

## Observable Contract

Copying an Array creates an independent value. Mutation, swap, and repeated
borrowing of the copy must leave the original unchanged. The stack checks
dynamic write/read paths separately from the constant-index disjointness
proofs.

```lace
func equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func main() -> Int32
{
    if equal(sum([3, 5, 7, 11]), 26) {} else { return 1 }

    var stack = SmallStack(storage: [0, 0, 0], count: 0)
    push(inout stack, 13)
    push(inout stack, 17)
    push(inout stack, 19)
    if equal(pop(inout stack), 19) {} else { return 2 }
    push(inout stack, 23)
    if equal(pop(inout stack), 23) {} else { return 3 }
    if equal(pop(inout stack), 17) {} else { return 4 }
    if equal(pop(inout stack), 13) {} else { return 5 }

    let original: Array<3, Int32> = [29, 31, 37]
    var copied = original
    copied[1] = 41
    if equal(original[1], 31) {} else { return 6 }
    if equal(copied[1], 41) {} else { return 7 }

    var rhs_values: Array<2, Int32> = [0, 0]
    rhs_values[0] = mutate_and_return(inout rhs_values[1])
    if equal(rhs_values[0], 43) {} else { return 8 }
    if equal(rhs_values[1], 47) {} else { return 9 }

    swap(inout copied[0], inout copied[2])
    if equal(copied[0], 37) {} else { return 10 }
    if equal(copied[2], 29) {} else { return 11 }

    var units: Array<2, Unit> = [(), ()]
    swap(inout units[0], inout units[1])

    increment(inout copied[1])
    increment(inout copied[1])
    if equal(copied[1], 43) {} else { return 12 }
    if equal(original[1], 31) {} else { return 13 }
    return 0
}
```
