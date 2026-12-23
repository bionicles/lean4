/-!
Tests static uniqueness propagation and tail-loop exclusivity specialization:
1. Unshared arrays mutate in-place via `_uniq` fast loop without copying.
2. Shared arrays fall back safely to CoW copy without mutating original.
3. Shared arrays on a 0-iteration / read-only path are NOT speculatively copied (`markLinear`-safe!).
-/

@[noinline] partial def bumpLoop (n : USize) (i : USize) (a : Array Nat) (b : ByteArray) : Array Nat × ByteArray :=
  if h : i < n then
    if hi : i.toNat < a.size then
      if hb : i.toNat < b.size then
        let a1 := a.uset i (a.uget i hi + 1) hi
        let a2 := a1.uset i (a1.uget i (by simp [a1]; exact hi) + 2) (by simp [a1]; exact hi)
        let b1 := b.uset i (b.uget i hb + 1) hb
        bumpLoop n (i + 1) a2 b1
      else (a, b)
    else (a, b)
  else (a, b)

@[noinline] def mkArr (n : Nat) : Array Nat := (Array.range n).map (· + 10)
@[noinline] def mkBA (n : Nat) : ByteArray := ByteArray.replicate n 1
@[noinline] unsafe def addrArr (a : @& Array Nat) : USize := ptrAddrUnsafe a
@[noinline] unsafe def addrBA (b : @& ByteArray) : USize := ptrAddrUnsafe b

unsafe def main (args : List String) : IO Unit := do
  let n := args.length + 4
  -- 1. Exclusive in-place loop
  let a := mkArr n
  let b := mkBA n
  let pa := addrArr a
  let pb := addrBA b
  let (a', b') := bumpLoop n.toUSize 0 a b
  IO.println s!"excl: a={a'} inPlace={addrArr a' == pa} b={b'} inPlace={addrBA b' == pb}"
  -- 2. Shared CoW fallback (originals untouched)
  let sa := mkArr (n + 1)
  let sb := mkBA (n + 1)
  let (sa', sb') := bumpLoop (n + 1).toUSize 0 sa sb
  IO.println s!"shared: sa={sa} sa'={sa'} copied={addrArr sa' != addrArr sa}"
  IO.println s!"sharedB: sb={sb} sb'={sb'} copied={addrBA sb' != addrBA sb}"
  -- 3. Shared 0-iteration (must NOT copy!)
  let za := mkArr (n + 2)
  let zb := mkBA (n + 2)
  let (za', zb') := bumpLoop 0 0 za zb
  IO.println s!"noop shared: sameA={addrArr za' == addrArr za} sameB={addrBA zb' == addrBA zb}"
