/-!
Tests unboxed multi-value struct returns (`___unbox`):
1. Single-constructor mixed struct (Array + ByteArray + UInt64 + USize) returned by value.
2. Multi-constructor tagged return (`Option String`, custom `StepRes` with heap + scalar fields).
3. Partial unpack / unused heap field drop (verifies proper cleanup without double-free/leak).
4. Borrowed read before drop + escaping return + higher-order closure call via boxed wrapper.
-/

structure MixOut where
  arr : Array Nat
  ba  : ByteArray
  w   : UInt64
  idx : USize

inductive StepRes where
  | ok (a : Array Nat) (s : String) (cnt : UInt64)
  | fail (a : Array Nat) (msg : String) (code : UInt32) (cnt : UInt64)

@[noinline] def mkMix (n : Nat) (tag : UInt64) : MixOut :=
  { arr := Array.replicate n (n + 1), ba := ByteArray.replicate n 7, w := tag + 42, idx := n.toUSize }

@[noinline] def stepFn (k : Nat) (a : Array Nat) : StepRes :=
  if k == 0 then
    .fail a s!"err_{k}" 99 123456789
  else
    .ok (a.push k) s!"ok_{k}" (k.toUInt64 * 100)

@[noinline] def maybeStr (b : Bool) (n : Nat) : Option String :=
  if b then some s!"val_{n}" else none

@[noinline] def escapeMix (n : Nat) : MixOut :=
  mkMix n 9

@[noinline] def applyHO (f : Nat → UInt64 → MixOut) (n : Nat) : Nat :=
  let m := f n 5
  m.arr.size + m.w.toNat + m.idx.toNat

def main (args : List String) : IO Unit := do
  let n := args.length + 3
  -- 1. Single-ctor full unpack
  let m := mkMix n 100
  IO.println s!"mix: {m.arr} {m.ba} w={m.w} idx={m.idx}"
  -- 2. Single-ctor partial unpack (drops `arr` and `ba`!)
  let m2 := mkMix (n + 1) 200
  IO.println s!"mix2 w={m2.w}"
  -- 3. Multi-ctor ok & fail
  let a0 := Array.replicate n 1
  match stepFn n a0 with
  | .ok a1 s1 c1 =>
    IO.println s!"step ok: {a1} {s1} {c1}"
    match stepFn 0 a1 with
    | .ok _ _ _ => IO.println "unexpected"
    | .fail a2 msg code c2 =>
      IO.println s!"step fail: {a2} {msg} {code} {c2}"
  | .fail _ _ _ _ => IO.println "unexpected"
  -- 4. Option String (some + none + ignored)
  let o1 := maybeStr true n
  let o2 := maybeStr false n
  let _ := maybeStr true (n + 5)
  IO.println s!"opt: {o1} {o2}"
  -- 5. Escaping return + higher-order boxed wrapper
  let me := escapeMix n
  IO.println s!"esc: {me.w} ho={applyHO mkMix n}"
