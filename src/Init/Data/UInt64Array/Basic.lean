/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.Data.UInt.Basic
import Init.Ext
public import Init.GetElem
public import Init.Data.ToString.Extra
public import Init.Data.Array.DecidableEq

@[expose] public section
universe u

structure UInt64Array where
  data : Array UInt64

attribute [extern "lean_uint64_array_mk"] UInt64Array.mk
attribute [extern "lean_uint64_array_data"] UInt64Array.data

namespace UInt64Array

@[extern "lean_sarray_dec_eq"]
def beq (lhs rhs : @& UInt64Array) : Bool :=
  lhs.data == rhs.data

instance : BEq UInt64Array where
  beq := beq

attribute [ext] UInt64Array

@[extern "lean_sarray_dec_eq"]
def decEq (lhs rhs : @& UInt64Array) : Decidable (lhs = rhs) :=
  decidable_of_decidable_of_iff (p := lhs.data.toList = rhs.data.toList)
    ⟨fun h => UInt64Array.ext (Array.ext' h), fun h => h ▸ rfl⟩

instance : DecidableEq UInt64Array := decEq

@[extern "lean_mk_empty_uint64_array"]
def emptyWithCapacity (c : @& Nat) : UInt64Array :=
  { data := #[] }

def empty : UInt64Array :=
  emptyWithCapacity 0

instance : Inhabited UInt64Array where
  default := empty

instance : EmptyCollection UInt64Array where
  emptyCollection := UInt64Array.empty

@[extern "lean_uint64_array_replicate"]
def replicate (n : @& Nat) (v : UInt64) : UInt64Array :=
  ⟨Array.replicate n v⟩

@[extern "lean_uint64_array_push"]
def push : UInt64Array → UInt64 → UInt64Array
  | ⟨ds⟩, b => ⟨ds.push b⟩

@[extern "lean_uint64_array_pop"]
def pop : UInt64Array → UInt64Array
  | ⟨ds⟩ => ⟨ds.pop⟩

@[extern "lean_uint64_array_shrink"]
def shrink (a : UInt64Array) (n : @& Nat) : UInt64Array :=
  ⟨a.data.shrink n⟩

@[extern "lean_uint64_array_append"]
def append (a : UInt64Array) (b : @& UInt64Array) : UInt64Array :=
  ⟨a.data ++ b.data⟩

instance : Append UInt64Array := ⟨UInt64Array.append⟩

@[extern "lean_uint64_array_size", tagged_return]
def size : (@& UInt64Array) → Nat
  | ⟨ds⟩ => ds.size

@[extern "lean_sarray_size", simp]
def usize (a : @& UInt64Array) : USize :=
  a.size.toUSize

@[extern "lean_uint64_array_uget"]
def uget : (a : @& UInt64Array) → (i : USize) → (h : i.toNat < a.size := by get_elem_tactic) → UInt64
  | ⟨ds⟩, i, h => ds[i]

@[extern "lean_uint64_array_fget"]
def get : (ds : @& UInt64Array) → (i : @& Nat) → (h : i < ds.size := by get_elem_tactic) → UInt64
  | ⟨ds⟩, i, h => ds[i]

@[extern "lean_uint64_array_get"]
def get! : (@& UInt64Array) → (@& Nat) → UInt64
  | ⟨ds⟩, i => ds[i]!

def get? (ds : UInt64Array) (i : Nat) : Option UInt64 :=
  if h : i < ds.size then some (ds.get i h) else none

instance : GetElem UInt64Array Nat UInt64 fun xs i => i < xs.size where
  getElem xs i h := xs.get i h

instance : GetElem UInt64Array USize UInt64 fun xs i => i.toNat < xs.size where
  getElem xs i h := xs.uget i h

@[extern "lean_uint64_array_uset"]
def uset : (a : UInt64Array) → (i : USize) → UInt64 → (h : i.toNat < a.size := by get_elem_tactic) → UInt64Array
  | ⟨ds⟩, i, v, h => ⟨ds.uset i v h⟩

@[extern "lean_uint64_array_fset"]
def set : (ds : UInt64Array) → (i : @& Nat) → UInt64 → (h : i < ds.size := by get_elem_tactic) → UInt64Array
  | ⟨ds⟩, i, d, h => ⟨ds.set i d h⟩

@[extern "lean_uint64_array_set"]
def set! : UInt64Array → (@& Nat) → UInt64 → UInt64Array
  | ⟨ds⟩, i, d => ⟨ds.set! i d⟩

@[extern "lean_uint64_array_uswap"]
def uswap : (a : UInt64Array) → (i j : USize) →
    (hi : i.toNat < a.size := by get_elem_tactic) →
    (hj : j.toNat < a.size := by get_elem_tactic) → UInt64Array
  | ⟨ds⟩, i, j, hi, hj => ⟨ds.swap i.toNat j.toNat hi hj⟩

@[never_extract, extern "lean_sarray_mark_linear"]
def markLinear (ds : UInt64Array) : UInt64Array := ds

@[simp, grind =] theorem markLinear_eq {ds : UInt64Array} : ds.markLinear = ds := rfl

@[never_extract, extern "lean_sarray_propagate_mark"]
def propagateMark (ds : @& UInt64Array) (es : UInt64Array) : UInt64Array := es

@[simp, grind =] theorem propagateMark_eq {ds es : UInt64Array} : ds.propagateMark es = es := rfl

def isEmpty (s : UInt64Array) : Bool :=
  s.size == 0

partial def toList (ds : UInt64Array) : List UInt64 :=
  let rec loop (i r) :=
    if h : i < ds.size then
      loop (i + 1) (ds[i] :: r)
    else
      r.reverse
  loop 0 []

end UInt64Array

def List.toUInt64Array (ds : List UInt64) : UInt64Array :=
  let rec loop
    | [], r => r
    | b :: ds, r => loop ds (r.push b)
  loop ds UInt64Array.empty

instance : ToString UInt64Array := ⟨fun ds => ds.toList.toString⟩
