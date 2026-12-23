/-!
Tests `Array.shrink`: an unshared array is shrunk in place, a shared one is copied without
mutating the original, and both scalar and heap-allocated elements are handled properly.
-/

@[noinline] def shrinkArr {α : Type} (a : Array α) (n : Nat) : Array α := a.shrink n

@[noinline] def mkNatArr (n : Nat) : Array Nat :=
  (Array.range n).map (· + 1)

@[noinline] def mkStrArr (n : Nat) : Array String :=
  (Array.range n).map fun i => s!"elem_{i}"

@[noinline] unsafe def addr {α : Type} (a : @& Array α) : USize := ptrAddrUnsafe a

unsafe def main (args : List String) : IO Unit := do
  let n := args.length + 5
  for k in [2, 9, 5, 0, 2 ^ 64 + n] do
    let a := mkNatArr n
    let p := addr a
    let b := shrinkArr a k
    IO.println s!"nat shrink {k}: {b}, in place: {addr b == p}"
  let a := mkNatArr n
  let b := shrinkArr a 3
  IO.println s!"nat shrink shared: {b} {a}, copied: {addr b != addr a}"
  let s := mkStrArr n
  let ps := addr s
  let s2 := shrinkArr s 2
  IO.println s!"str shrink 2: {s2}, in place: {addr s2 == ps}"
  let s3 := mkStrArr (n + 1)
  let s4 := shrinkArr s3 3
  IO.println s!"str shrink shared: {s4} {s3}, copied: {addr s4 != addr s3}"
