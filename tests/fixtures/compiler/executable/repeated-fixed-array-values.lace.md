// PROFILE: hosted-native-test
// RUN: %{lace} compile %s --environment-profile %{profile} --emit executable -o %{artifact}
// RUN: exit 0 -- %{artifact}

# Repeated Fixed-Array Values

A repeated Array evaluates one element and copies its value into independently
writable element places. Its count stays structural through generic
specialization, including the empty and deliberately nontrivial 256-element
cases.

## Generic Construction

The body retains one symbolic count. Each reachable call closes it without
expanding the function's source operation into an initializer list.

```lace
func repeat<N: Int>(value: Int32) -> Array<N, Int32>
{
    return [value; N]
}

struct Cell
{
    var value: Int32
}

struct GenericCell<Value>
{
    var value: Value
}

enum Optional<Value>
{
    case Some(Value)
    case None
}
```

## Observable Value Semantics

Mutating one copied element must affect neither its peers nor a separately
copied aggregate. Nested repetition applies the same rule recursively.

```lace
func equal(left: Int32, right: Int32) -> Bool
{
    if left < right { return false }
    if right < left { return false }
    return true
}

func observe_byte(value: Byte) -> Int32
{
    return 0
}

func main() -> Int32
{
    let empty = repeat<0>(5)
    if empty.count < 1 {} else { return 1 }

    let singleton = repeat<1>(7)
    if equal(singleton[0], 7) {} else { return 2 }

    let large = repeat<256>(11)
    if equal(large[0], 11) {} else { return 3 }
    if equal(large[255], 11) {} else { return 4 }

    let original: Array<3, Int32> = [13; 3]
    var copied = original
    copied[1] = 17
    if equal(copied[0], 13) {} else { return 5 }
    if equal(copied[1], 17) {} else { return 6 }
    if equal(copied[2], 13) {} else { return 7 }
    if equal(original[1], 13) {} else { return 8 }

    var nested: Array<3, Array<2, Int32>> = [[19; 2]; 3]
    nested[1][0] = 23
    if equal(nested[0][0], 19) {} else { return 9 }
    if equal(nested[1][0], 23) {} else { return 10 }
    if equal(nested[1][1], 19) {} else { return 11 }

    let units: Array<256, Unit> = [(); 256]
    if units.count < 257 {} else { return 12 }
    if units.count < 256 { return 13 }

    var cells: Array<2, Cell> = [Cell(value: 29); 2]
    cells[0].value = 31
    if equal(cells[0].value, 31) {} else { return 14 }
    if equal(cells[1].value, 29) {} else { return 15 }

    var generic_cells: Array<2, GenericCell<Int32>> =
        [GenericCell<Int32>(value: 37); 2]
    generic_cells[0].value = 41
    if equal(generic_cells[0].value, 41) {} else { return 16 }
    if equal(generic_cells[1].value, 37) {} else { return 17 }

    let optional: Optional<Int32> = Optional<Int32>.Some(43)
    let optionals: Array<2, Optional<Int32>> = [optional; 2]
    let selected: Int32 = match optionals[1]
    {
    case .Some(let value): value
    case .None: 0
    }
    if equal(selected, 43) {} else { return 18 }

    let bytes: Array<2, Byte> = [255; 2]
    if observe_byte(bytes[1]) < 1 {} else { return 19 }
    return 0
}
```
