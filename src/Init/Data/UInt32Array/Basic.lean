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

structure UInt32Array where
  data : Array UInt32

attribute [extern "lean_uint32_array_mk"] UInt32Array.mk
attribute [extern "lean_uint32_array_data"] UInt32Array.data

namespace UInt32Array

@[extern "lean_sarray_dec_eq"]
def beq (lhs rhs : @& UInt32Array) : Bool :=
  lhs.data == rhs.data

instance : BEq UInt32Array where
  beq := beq

attribute [ext] UInt32Array

@[extern "lean_sarray_dec_eq"]
def decEq (lhs rhs : @& UInt32Array) : Decidable (lhs = rhs) :=
  decidable_of_decidable_of_iff (p := lhs.data.toList = rhs.data.toList)
    ⟨fun h => UInt32Array.ext (Array.ext' h), fun h => h ▸ rfl⟩

instance : DecidableEq UInt32Array := decEq

@[extern "lean_mk_empty_uint32_array"]
def emptyWithCapacity (c : @& Nat) : UInt32Array :=
  { data := #[] }

def empty : UInt32Array :=
  emptyWithCapacity 0

instance : Inhabited UInt32Array where
  default := empty

instance : EmptyCollection UInt32Array where
  emptyCollection := UInt32Array.empty

@[extern "lean_uint32_array_replicate"]
def replicate (n : @& Nat) (v : UInt32) : UInt32Array :=
  ⟨Array.replicate n v⟩

@[extern "lean_uint32_array_push"]
def push : UInt32Array → UInt32 → UInt32Array
  | ⟨ds⟩, b => ⟨ds.push b⟩

@[extern "lean_uint32_array_pop"]
def pop : UInt32Array → UInt32Array
  | ⟨ds⟩ => ⟨ds.pop⟩

@[extern "lean_uint32_array_shrink"]
def shrink (a : UInt32Array) (n : @& Nat) : UInt32Array :=
  ⟨a.data.shrink n⟩

@[extern "lean_uint32_array_append"]
def append (a : UInt32Array) (b : @& UInt32Array) : UInt32Array :=
  ⟨a.data ++ b.data⟩

instance : Append UInt32Array := ⟨UInt32Array.append⟩

@[extern "lean_uint32_array_size", tagged_return]
def size : (@& UInt32Array) → Nat
  | ⟨ds⟩ => ds.size

@[extern "lean_sarray_size", simp]
def usize (a : @& UInt32Array) : USize :=
  a.size.toUSize

@[extern "lean_uint32_array_uget"]
def uget : (a : @& UInt32Array) → (i : USize) → (h : i.toNat < a.size := by get_elem_tactic) → UInt32
  | ⟨ds⟩, i, h => ds[i]

@[extern "lean_uint32_array_fget"]
def get : (ds : @& UInt32Array) → (i : @& Nat) → (h : i < ds.size := by get_elem_tactic) → UInt32
  | ⟨ds⟩, i, h => ds[i]

@[extern "lean_uint32_array_get"]
def get! : (@& UInt32Array) → (@& Nat) → UInt32
  | ⟨ds⟩, i => ds[i]!

def get? (ds : UInt32Array) (i : Nat) : Option UInt32 :=
  if h : i < ds.size then some (ds.get i h) else none

instance : GetElem UInt32Array Nat UInt32 fun xs i => i < xs.size where
  getElem xs i h := xs.get i h

instance : GetElem UInt32Array USize UInt32 fun xs i => i.toNat < xs.size where
  getElem xs i h := xs.uget i h

@[extern "lean_uint32_array_uset"]
def uset : (a : UInt32Array) → (i : USize) → UInt32 → (h : i.toNat < a.size := by get_elem_tactic) → UInt32Array
  | ⟨ds⟩, i, v, h => ⟨ds.uset i v h⟩

@[extern "lean_uint32_array_fset"]
def set : (ds : UInt32Array) → (i : @& Nat) → UInt32 → (h : i < ds.size := by get_elem_tactic) → UInt32Array
  | ⟨ds⟩, i, d, h => ⟨ds.set i d h⟩

@[extern "lean_uint32_array_set"]
def set! : UInt32Array → (@& Nat) → UInt32 → UInt32Array
  | ⟨ds⟩, i, d => ⟨ds.set! i d⟩

@[extern "lean_uint32_array_uswap"]
def uswap : (a : UInt32Array) → (i j : USize) →
    (hi : i.toNat < a.size := by get_elem_tactic) →
    (hj : j.toNat < a.size := by get_elem_tactic) → UInt32Array
  | ⟨ds⟩, i, j, hi, hj => ⟨ds.swap i.toNat j.toNat hi hj⟩

@[never_extract, extern "lean_sarray_mark_linear"]
def markLinear (ds : UInt32Array) : UInt32Array := ds

@[simp, grind =] theorem markLinear_eq {ds : UInt32Array} : ds.markLinear = ds := rfl

@[never_extract, extern "lean_sarray_propagate_mark"]
def propagateMark (ds : @& UInt32Array) (es : UInt32Array) : UInt32Array := es

@[simp, grind =] theorem propagateMark_eq {ds es : UInt32Array} : ds.propagateMark es = es := rfl

def isEmpty (s : UInt32Array) : Bool :=
  s.size == 0

partial def toList (ds : UInt32Array) : List UInt32 :=
  let rec loop (i r) :=
    if h : i < ds.size then
      loop (i + 1) (ds[i] :: r)
    else
      r.reverse
  loop 0 []

end UInt32Array

def List.toUInt32Array (ds : List UInt32) : UInt32Array :=
  let rec loop
    | [], r => r
    | b :: ds, r => loop ds (r.push b)
  loop ds UInt32Array.empty

instance : ToString UInt32Array := ⟨fun ds => ds.toList.toString⟩
