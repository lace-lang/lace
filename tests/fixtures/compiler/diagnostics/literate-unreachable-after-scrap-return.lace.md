// RUN: not %{lace} compile %s --environment-profile %{profile} --emit hir 2>&1 | %{filecheck} %s

# Reachability Across Statement Scraps

The reference itself is reachable. Its first appended definition continues
through a nested reference whose definition returns from the surrounding
function. Reachability must then cross into the later appended definition and
back to the direct outer statement without restarting at either HIR wrapper.

```lace
func assembled() -> Int32
{
    <<assembled body>>
    return missing_outer
}
```

The nested reference occurs before the second appending definition in effective
statement order.

```lace
<<assembled body>>+=
    ()
    <<nested return>>
```

The first statement here begins the one maximal unreachable suffix. It is a
scrap reference, so the reachability diagnostic belongs to the reference site
even though its definition contributes no statements. Semantic checking must
still diagnose the independent unknown name later in the suffix.

```lace
<<assembled body>>+=
    <<empty unreachable tail>>
    return missing_append
```

```lace
<<nested return>>=
    return 1
```

```lace
<<empty unreachable tail>>=
```

// CHECK: error: statement is unreachable
// CHECK: literate-unreachable-after-scrap-return.lace.md:34:5: control cannot reach this statement
// CHECK: error: unknown name `missing_append`
// CHECK: name is not bound in this scope
// CHECK: error: unknown name `missing_outer`
// CHECK: name is not bound in this scope
// CHECK-NOT: error: statement is unreachable
// CHECK-NOT: may reach its closing brace
// CHECK-NOT: statement is unreachable after an LIR terminator
// PROFILE: minimal-host-test
