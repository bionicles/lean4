/-!
Tests `UInt32Array` and `UInt64Array`: unboxed scalar array ops, in-place mutation/shrink/uswap,
shared CoW copy semantics, append, and equality.
-/

@[noinline] def mkU32 (n : Nat) : UInt32Array :=
  Id.run do
    let mut a := UInt32Array.emptyWithCapacity n
    for i in [:n] do
      a := a.push (i.toUInt32 + 1)
    return a

@[noinline] def mkU64 (n : Nat) : UInt64Array :=
  Id.run do
    let mut a := UInt64Array.emptyWithCapacity n
    for i in [:n] do
      a := a.push ((i.toUInt64 + 1) <<< 32 ||| (i.toUInt64 + 10))
    return a

@[noinline] unsafe def addr32 (a : @& UInt32Array) : USize := ptrAddrUnsafe a
@[noinline] unsafe def addr64 (a : @& UInt64Array) : USize := ptrAddrUnsafe a

unsafe def main (args : List String) : IO Unit := do
  let n := args.length + 5
  let r32 := UInt32Array.replicate n 42
  IO.println s!"rep32: {r32} eq={r32 == UInt32Array.replicate n 42}"
  let a32 := mkU32 n
  let p32 := addr32 a32
  let a32 := if h0 : (0 : USize).toNat < a32.size then
               if h4 : (4 : USize).toNat < a32.size then a32.uswap 0 4 h0 h4 else a32
             else a32
  let a32 := a32.shrink 3
  IO.println s!"u32 swap+shrink: {a32}, in place: {addr32 a32 == p32}"
  let s32 := mkU32 (n + 1)
  let s32b := s32.shrink 2
  IO.println s!"u32 shared shrink: {s32b} {s32}, copied: {addr32 s32b != addr32 s32}"
  let ap32 := s32b ++ UInt32Array.replicate 2 99
  IO.println s!"u32 append: {ap32} size={ap32.size}"

  let r64 := UInt64Array.replicate 3 0x100000007
  IO.println s!"rep64: {r64} eq={r64 == UInt64Array.replicate 3 0x100000007}"
  let a64 := mkU64 n
  let p64 := addr64 a64
  let a64 := if h1 : (1 : USize).toNat < a64.size then a64.uset 1 0xdeadbeef h1 else a64
  let a64 := a64.pop
  let a64 := a64.shrink 2
  IO.println s!"u64 uset+pop+shrink: {a64}, in place: {addr64 a64 == p64}"
  let s64 := mkU64 (n + 1)
  let s64b := s64.shrink 2
  IO.println s!"u64 shared shrink: {s64b} {s64}, copied: {addr64 s64b != addr64 s64}"
