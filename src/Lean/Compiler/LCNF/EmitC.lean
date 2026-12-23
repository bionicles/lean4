/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.CompilerM
import Lean.Compiler.LCNF.EmitUtil
import Lean.Compiler.NameMangling
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.ExportAttr
import Lean.Compiler.ModPkgExt
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Compiler.ClosedTermCache
import Lean.Runtime
import Lean.Compiler.LCNF.Internalize
import Lean.Compiler.InitAttr
import Init.Omega
import Init.While
import Lean.Compiler.LCNF.SimpCase
import Lean.Compiler.LCNF.PrettyPrinter
import Lean.Compiler.LCNF.Util

namespace Lean.Compiler.LCNF

def leanMainFn := "_lean_main"

namespace ImpureType

def Lean.Expr.toCType : Expr → String
  | float => "double"
  | float32 => "float"
  | uint8 => "uint8_t"
  | uint16 => "uint16_t"
  | uint32 => "uint32_t"
  | uint64 => "uint64_t"
  | usize => "size_t"
  | object => "lean_object*"
  | tagged => "lean_object*"
  | tobject => "lean_object*"
  | erased => "lean_object*"
  | void => "lean_object*"
  | _ => unreachable!

def Lean.Expr.unboxOpName (t : Expr) : String :=
  match t with
  | usize => "lean_unbox_usize"
  | uint32 => "lean_unbox_uint32"
  | uint64 => "lean_unbox_uint64"
  | float => "lean_unbox_float"
  | float32 => "lean_unbox_float32"
  | _ => "lean_unbox"

def Lean.Expr.boxOpName (t : Expr) : String :=
  match t with
  | usize => "lean_box_usize"
  | uint32 => "lean_box_uint32"
  | uint64 => "lean_box_uint64"
  | float => "lean_box_float"
  | float32 => "lean_box_float32"
  | _ => "lean_box"

def Lean.Expr.sprojOpName (t : Expr) : String :=
  match t with
  | float => "lean_ctor_get_float"
  | float32 => "lean_ctor_get_float32"
  | uint8 => "lean_ctor_get_uint8"
  | uint16 => "lean_ctor_get_uint16"
  | uint32 => "lean_ctor_get_uint32"
  | uint64 => "lean_ctor_get_uint64"
  | _ => unreachable!

def Lean.Expr.ssetOpName (t : Expr) : String :=
  match t with
  | float => "lean_ctor_set_float"
  | float32 => "lean_ctor_set_float32"
  | uint8 => "lean_ctor_set_uint8"
  | uint16 => "lean_ctor_set_uint16"
  | uint32 => "lean_ctor_set_uint32"
  | uint64 => "lean_ctor_set_uint64"
  | _ => unreachable!

def Lean.Expr.closedTermReadOpName (t : Expr) : String :=
  match t with
  | float => "lean_float_once"
  | float32 => "lean_float32_once"
  | uint8 => "lean_uint8_once"
  | uint16 => "lean_uint16_once"
  | uint32 => "lean_uint32_once"
  | uint64 => "lean_uint64_once"
  | usize => "lean_usize_once"
  | object | tobject | tagged | void => "lean_obj_once"
  | _ => unreachable!

end ImpureType

open ImpureType

structure UnboxLayout where
  hasTag   : Bool
  maxObjs  : Nat
  maxUSize : Nat
  maxSSize : Nat
  deriving BEq, Hashable, Inhabited

def UnboxLayout.cTypeName (l : UnboxLayout) : String :=
  s!"lean_unbox_ret_{if l.hasTag then 1 else 0}_{l.maxObjs}_{l.maxUSize}_{l.maxSSize}"

structure UnboxFnInfo where
  layout : UnboxLayout
  ctors  : Array CtorInfo
  deriving Inhabited

structure UnboxCallSiteInfo where
  fnInfo : UnboxFnInfo
  deriving Inhabited

structure Context where
  /--
  Declarations from the current module in topologically sorted order.
  -/
  localDecls : Array (Decl .impure)
  /--
  Signatures of declarations from other modules.
  -/
  otherModuleDecls : Array (Signature .impure)
  /--
  The name of the current module
  -/
  modName : Name
  /--
  The function that is currently being emitted.
  -/
  currFn : Name := default
  /--
  The parameters of the function that is currently being emitted.
  -/
  currParams : Array (Param .impure) := #[]
  /--
  Map from `LetDecl.fvarId` to rewritten exclusive C helper name (e.g. `lean_array_uset_uniq`).
  -/
  uniqRewrites : Std.HashMap FVarId String := {}
  /--
  For specialized `___uniq` tail-recursive loops: the `(paramIdx, fvarId)` pairs assumed exclusive
  at `_start:`, the per-tail-call provably-exclusive set, and the fallback exported C function name.
  -/
  currUniqParams : Array (Nat × FVarId) := #[]
  tailCallUniq : Std.HashMap FVarId FVarIdSet := {}
  currFallbackCName : Option String := none
  /--
  Local functions eligible for unboxed multi-value C struct returns (`___unbox`).
  -/
  unboxFns : NameMap UnboxFnInfo := {}
  /--
  When emitting a `___unbox` function body: its return layout and map of local return ctor fvars.
  -/
  currUnboxRetLayout? : Option UnboxLayout := none
  currUnboxRetCtors   : Std.HashMap FVarId CtorInfo := {}
  /--
  In a caller body: non-escaping call-result fvars receiving an unboxed struct from `___unbox`.
  -/
  unboxCallVars : Std.HashMap FVarId UnboxFnInfo := {}
  /--
  Statically known active constructor for an unboxed call-result fvar (single-ctor or inside `.cases`).
  -/
  unboxKnownCtor : Std.HashMap FVarId CtorInfo := {}
  /--
  Map from any fvar (return-ctor or unboxed call-result) to its C struct type name.
  -/
  unboxVarCType : Std.HashMap FVarId String := {}
  /--
  For ownership-transfer `inc`/`dec` cancellation on unboxed call-result unpacks:
  - `unboxIncReduce`: projected-field fvars whose first `.inc x n` is reduced by 1 (0 => skip).
  - `unboxDecSkip`: per unboxed call-result fvar (paired with active ctor), object field indices
    whose ownership was transferred directly to a projected var (skip `lean_dec(res.o[i])`).
  -/
  unboxIncReduce : Std.HashSet FVarId := {}
  unboxDecSkip   : Std.HashMap FVarId (Std.HashSet Nat) := {}

structure State where
  buf : String := ""
  varMangleCache : Std.HashMap Name String := {}
  funMangleCache : Std.HashMap Name String := {}
  funInitMangleCache : Std.HashMap Name String := {}

abbrev EmitM := ReaderT Context StateRefT State CompilerM

@[inline] def getModName : EmitM Name := return (← read).modName

@[inline] def getModInitFn (phases : IRPhases) : EmitM String := do
  let pkg? := (← getEnv).getModulePackage?
  return mkModuleInitializationFunctionName (phases := phases) (← getModName) pkg?

@[inline] def getCurrFn : EmitM Name := return (← read).currFn

@[inline] def getCurrParams : EmitM (Array (Param .impure)) := return (← read).currParams

@[inline] def getLocalDecls : EmitM (Array (Decl .impure)) := return (← read).localDecls

@[inline] def getOtherModuleDecls : EmitM (Array (Signature .impure)) :=
  return (← read).otherModuleDecls

class EmitToString (α : Type) where
  toEmitString : α → EmitM String

instance (priority := low) [ToString α] : EmitToString α where
  toEmitString x := return toString x

instance : EmitToString Name where
  toEmitString v := do
    modifyGet fun s =>
      if let some mangled := s.varMangleCache[v]? then
        (mangled, s)
      else
        let mangled := v.mangle (pre := "v_")
        (mangled, { s with varMangleCache := s.varMangleCache.insert v mangled })

instance : EmitToString FVarId where
  toEmitString fvarId := do EmitToString.toEmitString (← getBinderName fvarId)

def Arg.toCString (a : Arg .impure) : EmitM String := do
  match a with
  | .fvar fvarId => EmitToString.toEmitString fvarId
  | .erased => return "lean_box(0)"

instance : EmitToString (Arg .impure) where
  toEmitString a := a.toCString


@[inline] def emit [EmitToString α] (a : α) : EmitM Unit := do
  let str ← EmitToString.toEmitString a
  modify fun out => { out with buf := out.buf ++ str }

@[inline] def emitLn [EmitToString α] (a : α) : EmitM Unit := do
  emit a; emit "\n"

@[inline]
def emitCApp1 {α : Type} [EmitToString α] (fn : String) (arg : α) : EmitM Unit := do
  emit fn; emit "("; emit arg; emit ")"

@[inline]
def emitCApp2 {α β : Type} [EmitToString α] [EmitToString β] (fn : String) (arg1 : α) (arg2 : β) :
    EmitM Unit := do
  emit fn; emit "("; emit arg1; emit ", "; emit arg2; emit ")"

@[inline]
def emitCApp3 {α β γ : Type} [EmitToString α] [EmitToString β] [EmitToString γ] (fn : String)
    (arg1 : α) (arg2 : β) (arg3 : γ) : EmitM Unit := do
  emit fn; emit "("; emit arg1; emit ", "; emit arg2; emit ", "; emit arg3; emit ")"

def toStringArgs (ys : Array (Arg .impure)) : EmitM (List String) :=
  ys.toList.mapM (·.toCString)

def emitArgs (args : Array (Arg .impure)) : EmitM Unit := do
  for h : i in 0...args.size do
    if i > 0 then emit ", "
    emit args[i]

def emitLns [EmitToString α] (as : List α) : EmitM Unit :=
  as.forM fun a => emitLn a

@[inline] def withEmitBlock (x : EmitM α) : EmitM α := do
  emitLn "{"
  let ret ← x
  emitLn "}"
  return ret

def toDigit (c : Nat) : String :=
  String.singleton c.digitChar

def quoteString (s : String) : String :=
  let q := "\"";
  let q := s.foldl
    (fun q c => q ++
      if c == '\n' then "\\n"
      else if c == '\r' then "\\r"
      else if c == '\t' then "\\t"
      else if c == '\\' then "\\\\"
      else if c == '\"' then "\\\""
      else if c == '?' then "\\?" -- avoid trigraphs
      else if c.toNat <= 31 then
        -- Use octal escapes instead of hex escapes because C hex escapes are
        -- greedy: "\x01abc" would be parsed as the single escape \x01abc rather
        -- than \x01 followed by "abc".  Octal escapes consume at most 3 digits.
        let n := c.toNat
        "\\" ++ toDigit (n / 64) ++ toDigit ((n / 8) % 8) ++ toDigit (n % 8)
      -- TODO(Leo): we should use `\unnnn` for escaping unicode characters.
      else String.singleton c)
    q;
  q ++ "\""

/-- Quotes arbitrary bytes as a C string literal, escaping everything but alphanumerics. -/
def quoteBytes (b : ByteArray) : String :=
  let q := b.foldl (init := "\"") fun q c =>
    let n := c.toNat
    if ('0'.toNat ≤ n && n ≤ '9'.toNat) || ('a'.toNat ≤ n && n ≤ 'z'.toNat) ||
        ('A'.toNat ≤ n && n ≤ 'Z'.toNat) || n == ' '.toNat then
      q.push (Char.ofNat n)
    else
      q ++ "\\" ++ toDigit (n / 64) ++ toDigit ((n / 8) % 8) ++ toDigit (n % 8)
  q ++ "\""

def throwInvalidExportName (n : Name) : EmitM α :=
  throwError s!"invalid export name '{n}'"

def toCName (n : Name) : EmitM String := do
  if let some cached := (← get).funMangleCache[n]? then
    return cached
  let mangled ← go
  modify fun s => { s with funMangleCache := s.funMangleCache.insert n mangled }
  return mangled
where
  go : EmitM String := do
    let env ← getEnv
    -- TODO: we should support simple export names only
    match getExportNameFor? env n with
    | some (.str .anonymous s) => return s
    | some _                   => throwInvalidExportName n
    | none                     => return if n == `main then leanMainFn else getSymbolStem env n

def emitCName (n : Name) : EmitM Unit :=
  toCName n >>= emit

def toCInitName (n : Name) : EmitM String := do
  if let some cached := (← get).funInitMangleCache[n]? then
    return cached
  let mangled ← go
  modify fun s => { s with funInitMangleCache := s.funInitMangleCache.insert n mangled }
  return mangled
where
  go : EmitM String := do
    let env ← getEnv;
    -- TODO: we should support simple export names only
    match getExportNameFor? env n with
    | some (.str .anonymous s) => return "_init_" ++ s
    | some _                   => throwInvalidExportName n
    | none                     => return "_init_" ++ getSymbolStem env n

def emitCInitName (n : Name) : EmitM Unit :=
  toCInitName n >>= emit

def emitFileHeader : EmitM Unit := do
  let env ← getEnv
  let modName ← getModName
  emitLn "// Lean compiler output"
  emitLn s!"// Module: {modName}"
  emit "// Imports:"
  env.imports.forM fun m => emit (" " ++ toString m)
  emitLn ""
  emitLn "#include <lean/lean.h>"
  emitLns [
    "#if defined(__clang__)",
    "#pragma clang diagnostic ignored \"-Wunused-parameter\"",
    "#pragma clang diagnostic ignored \"-Wunused-label\"",
    "#elif defined(__GNUC__) && !defined(__CLANG__)",
    "#pragma GCC diagnostic ignored \"-Wunused-parameter\"",
    "#pragma GCC diagnostic ignored \"-Wunused-label\"",
    "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"",
    "#endif",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif"
  ]

def ctorScalarSizeExpression (usize : Nat) (ssize : Nat) : String :=
  if usize == 0 then
    s!"{ssize}"
  else if ssize == 0 then
    s!"sizeof(size_t)*{usize}"
  else
    s!"sizeof(size_t)*{usize} + {ssize}"

structure GroundState where
  auxCounter : Nat := 0

abbrev GroundM := StateRefT GroundState EmitM

partial def emitGroundDecl (decl : Decl .impure) (cppBaseName : String) : EmitM Unit := do
  let some ground := getSimpleGroundExpr (← getEnv) decl.name | unreachable!
  discard <| compileGround ground |>.run {}
where
  compileGround (e : SimpleGroundExpr) : GroundM Unit := do
    let valueName ← compileGroundToValue e
    let declPrefix := if isClosedTermName (← getEnv) decl.name then "static" else "LEAN_EXPORT"
    emitLn <| s!"{declPrefix} const lean_object* {cppBaseName} = (const lean_object*)&{valueName};"

  compileGroundToValue (e : SimpleGroundExpr) : GroundM String := do
    match e with
    | .ctor cidx objArgs usizeArgs scalarArgs =>
      let val ← compileCtor cidx objArgs usizeArgs scalarArgs
      mkValueCLit "lean_ctor_object" val
    | .string data =>
      let leanStringTag := 249
      let header := mkHeader 0 0 leanStringTag
      let size := data.utf8ByteSize + 1 -- null byte
      let length := data.length
      let data : String := quoteString data
      mkValueCLit
        "lean_string_object"
        s!"\{.m_header = {header}, .m_size = {size}, .m_capacity = {size}, .m_length = {length}, .m_data = {data}}"
    | .pap func args =>
      let numFixed := args.size
      let leanClosureTag := 245
      let header := mkHeader s!"sizeof(lean_closure_object) + sizeof(void*)*{numFixed}" 0 leanClosureTag
      let funPtr := s!"(void*){← toCName func}"
      let arity := (← getImpureSignature? func).get!.params.size
      let args ← args.mapM groundArgToCLit
      let argArray := String.intercalate "," args.toList
      mkValueCLit
        "lean_closure_object"
        s!"\{.m_header = {header}, .m_fun = {funPtr}, .m_arity = {arity}, .m_num_fixed = {numFixed}, .m_objs = \{{argArray}} }"
    | .nameMkStr args =>
      let obj ← groundNameMkStrToCLit args
      mkValueCLit "lean_ctor_object" obj
    | .array elems =>
      let leanArrayTag := 246
      let header := mkHeader s!"sizeof(lean_array_object) + sizeof(void*)*{elems.size}" 0 leanArrayTag
      let elemLits ← elems.mapM groundArgToCLit
      let dataArray := String.intercalate "," elemLits.toList
      mkValueCLit
        "lean_array_object"
        s!"\{.m_header = {header}, .m_size = {elems.size}, .m_capacity = {elems.size}, .m_data = \{{dataArray}}}"
    | .byteArray data =>
      let leanScalarArrayTag := 248
      let elemSize : Nat := 1
      let header := mkHeader s!"sizeof(lean_sarray_object) + {data.size}" elemSize leanScalarArrayTag
      let dataLits := data.map toString
      let dataArray := String.intercalate "," dataLits.toList
      mkValueCLit
        "lean_sarray_object"
        s!"\{.m_header = {header}, .m_size = {data.size}, .m_capacity = {data.size}, .m_data = \{{dataArray}}}"
    | .reference refDecl => findValueDecl refDecl

  mkValueName (name : String) : String :=
    name ++ "_value"

  mkAuxValueName (name : String) (idx : Nat) : String :=
    mkValueName name ++ s!"_aux_{idx}"

  mkAuxDecl (type value : String) : GroundM String := do
    let idx ← modifyGet fun s => (s.auxCounter, { s with auxCounter := s.auxCounter + 1 })
    let name := mkAuxValueName cppBaseName idx
    emitLn <| s!"static const {type} {name} = {value};"
    return name

  mkValueCLit (type value : String) : GroundM String := do
    let valueName := mkValueName cppBaseName
    emitLn <| s!"static const {type} {valueName} = {value};"
    return valueName

  groundNameMkStrToCLit (args : Array (Name × UInt64)) : GroundM String := do
    assert! args.size > 0
    if h : args.size = 1 then
      let (ref, hash) := args[0]
      let hash := uint64ToByteArrayLE hash
      compileCtor 1 #[.tagged 0, .reference ref] #[] hash
    else
      let (ref, hash) := args.back!
      let args := args.pop
      let lit ← groundNameMkStrToCLit args
      let auxName ← mkAuxDecl "lean_ctor_object" lit
      let hash := uint64ToByteArrayLE hash
      compileCtor 1 #[.rawReference auxName, .reference ref] #[] hash

  groundArgToCLit (a : SimpleGroundArg) : GroundM String := do
    match a with
    | .tagged val => return s!"((lean_object*)(((size_t)({val}) << 1) | 1))"
    | .reference decl =>  return s!"((lean_object*)&{← findValueDecl decl})"
    | .rawReference decl => return s!"((lean_object*)&{decl})"

  findValueDecl (decl : Name) : GroundM String := do
    let mut decl := decl
    while true do
      if let some (.reference ref) := getSimpleGroundExpr (← getEnv) decl then
        decl := ref
      else
        break
    return mkValueName (← toCName decl)

  compileCtor (cidx : Nat) (objArgs : Array SimpleGroundArg) (usizeArgs : Array UInt64)
      (scalarArgs : Array UInt8) : GroundM String := do
    let header := mkCtorHeader objArgs.size usizeArgs.size scalarArgs.size cidx
    let objArgs ← objArgs.mapM groundArgToCLit
    let usizeArgs : Array String := usizeArgs.map fun val => s!"(lean_object*)(size_t)({val}ULL)"
    assert! scalarArgs.size % 8 == 0
    let scalarArgs : Array String := Id.run do
      let chunks := scalarArgs.size / 8
      let mut packed := Array.emptyWithCapacity chunks
      for h : idx in 0...chunks do
        have : idx * 8 + 7 < scalarArgs.size := by
          have : idx < scalarArgs.size / 8 := Std.Rco.lt_upper_of_mem h
          omega
        let b1 := scalarArgs[idx * 8]
        let b2 := scalarArgs[idx * 8 + 1]
        let b3 := scalarArgs[idx * 8 + 2]
        let b4 := scalarArgs[idx * 8 + 3]
        let b5 := scalarArgs[idx * 8 + 4]
        let b6 := scalarArgs[idx * 8 + 5]
        let b7 := scalarArgs[idx * 8 + 6]
        let b8 := scalarArgs[idx * 8 + 7]
        let lit := s!"LEAN_SCALAR_PTR_LITERAL({b1}, {b2}, {b3}, {b4}, {b5}, {b6}, {b7}, {b8})"
        packed := packed.push lit
      return packed
    let argArray := String.intercalate "," (objArgs ++ usizeArgs ++ scalarArgs).toList
    return s!"\{.m_header = {header}, .m_objs = \{{argArray}}}"

  mkCtorHeader (numObjs : Nat) (usize : Nat) (ssize : Nat) (tag : Nat) : String :=
    let size := s!"sizeof(lean_ctor_object) + sizeof(void*)*{numObjs} + {ctorScalarSizeExpression usize ssize}"
    mkHeader size numObjs tag

  mkHeader {α : Type} [ToString α] (csSz : α) (other : Nat) (tag : Nat) : String :=
    s!"\{.m_rc = 0, .m_cs_sz = {csSz}, .m_other = {other}, .m_tag = {tag}}"

def toOnceTokenName (cppBaseName : String) : String :=
  s!"{cppBaseName}_once"

@[inline]
def paramsWithoutVoid (ps : Array (Param .impure)) :=
  ps.filter (!·.type.isVoid)

@[inline]
def paramsWithoutErased (ps : Array (Param .impure)) :=
  ps.filter (!·.type.isErased)

def emitFnDecls : EmitM Unit := do
  (← getOtherModuleDecls).forM fun sig => do
    match getExternNameFor (← getEnv) `c sig.name with
    | some externName => emitExternDecl sig externName
    | none => emitFnDeclStandard sig true
  (← getLocalDecls).forM fun decl => do
    match getExternNameFor (← getEnv) `c decl.name with
    | some externName => emitExternDecl decl.toSignature externName
    | none => emitFnDecl decl false
where
  emitExternDecl (sig : Signature .impure) (externName : String) : EmitM Unit := do
    let env ← getEnv
    let extC := isExternC env sig.name
    emitFnDeclAux sig externName extC

  emitFnDecl (decl : Decl .impure) (isExternal : Bool) : EmitM Unit := do
    let env ← getEnv
    let cppBaseName ← toCName decl.name
    if isSimpleGroundDecl env decl.name then
      emitGroundDecl decl cppBaseName
    else if isClosedTermName env decl.name then
      emitFnDeclClosed decl cppBaseName
    else
      emitFnDeclStandard decl.toSignature isExternal

  emitFnDeclClosed (decl : Decl .impure) (cppBaseName : String) : EmitM Unit := do
    emitLn s!"static lean_once_cell_t {toOnceTokenName cppBaseName} = LEAN_ONCE_CELL_INITIALIZER;"
    emitLn s!"static {decl.type.toCType} {cppBaseName};"

  emitFnDeclStandard (sig : Signature .impure) (isExternal : Bool) : EmitM Unit := do
    let env ← getEnv
    let cppBaseName ← toCName sig.name
    emitFnDeclAux sig cppBaseName isExternal

  emitFnDeclAux (sig : Signature .impure) (cppBaseName : String) (isExternal : Bool) :
      EmitM Unit := do
    let ps := sig.params
    let env ← getEnv

    if ps.isEmpty then
      if isExternal then
        emit "extern "
      else
        emit "LEAN_EXPORT "
    else if !isExternal then
      emit "LEAN_EXPORT "
    emit <| sig.type.toCType ++ " " ++ cppBaseName
    unless ps.isEmpty do
      emit "("
      -- We omit void parameters, note that they are guaranteed not to occur in boxed functions
      let ps := paramsWithoutVoid ps
      -- We omit erased parameters for extern constants
      let ps := if isExternC env sig.name then paramsWithoutErased ps else ps
      if ps.size > closureMaxArgs && isBoxedName sig.name then
        emit "lean_object**"
      else
        ps.size.forM fun i _ => do
          if i > 0 then emit ", "
          emit ps[i].type.toCType
      emit ")"
    emitLn ";"

def offsetExpression (i : Nat) (offset : Nat) : String :=
  if i > 0 then
    if offset > 0 then
      s!"sizeof(void*)*{i} + {offset}"
    else
      s!"sizeof(void*)*{i}"
  else
    s!"{offset}"

def isTailCall (code : Code .impure) : EmitM Bool  :=
  match code with
  | .let { fvarId := fvarId, value := .fap declName _, .. } (.return fvarId') =>
    return fvarId == fvarId' && (← getCurrFn) == declName
  | _ => return false

def declareVars (code : Code .impure) : EmitM Bool :=
  go code false
where
  go (code : Code .impure) (didChange : Bool) : EmitM Bool := do
    match code with
    | .let decl k =>
      if ← isTailCall code then
        return didChange
      else
        declareVar decl.fvarId decl.binderName decl.type
        go k true
    | .jp decl k =>
      declareParams decl.params
      go k (didChange || !decl.params.isEmpty)
    | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
    | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => go k didChange
    | .cases .. | .return .. | .jmp .. | .unreach .. => return didChange


  declareVar (fvarId : FVarId) (binderName : Name) (type : Expr) : EmitM Unit := do
    if let some tyName := (← read).unboxVarCType[fvarId]? then
      emit tyName; emit " "; emit binderName; emit "; "
    else
      emit type.toCType; emit " "; emit binderName; emit "; "

  declareParams (ps : Array (Param .impure)) : EmitM Unit := do
    ps.forM fun p => declareVar p.fvarId p.binderName p.type

def emitLetDecl (decl : LetDecl .impure) : EmitM Unit := do
  match decl.value with
  | .ctor info args => emitCtor info args
  | .reset n fvarId => emitReset n fvarId
  | .reuse fvarId info update args => emitReuse fvarId info update args
  | .oproj i fvarId => emitOproj i fvarId
  | .uproj i fvarId => emitUproj i fvarId
  | .sproj n offset fvarId => emitSproj n offset fvarId
  | .fap fn args => emitFap fn args
  | .pap fn args => emitPap fn args
  | .fvar fvarId args => emitAp fvarId args
  | .box ty fvarId => emitBox ty fvarId
  | .unbox fvarId => emitUnbox fvarId
  | .isShared fvarId => emitIsShared fvarId
  | .lit v => emitLit v
  | .erased => emitErased
where
  emitAllocCtor (info : CtorInfo) : EmitM Unit :=
    emitCApp3 "lean_alloc_ctor" info.cidx info.size (ctorScalarSizeExpression info.usize info.ssize)

  emitCtorSetArgs (targetId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    for h : i in 0...args.size do
      let arg := args[i]
      emitCApp3 "lean_ctor_set" targetId i arg; emitLn ";"

  emitCtor (info : CtorInfo) (args : Array (Arg .impure)) : EmitM Unit := do
    if let some layout := (← read).currUnboxRetLayout? then
      if (← read).currUnboxRetCtors.contains decl.fvarId then
        if layout.hasTag then
          emit decl.binderName; emit ".tag = "; emit info.cidx; emitLn ";"
        for h : i in 0...args.size do
          emit decl.binderName; emit ".o["; emit i; emit "] = "; emit args[i]; emitLn ";"
        for i in args.size...layout.maxObjs do
          emit decl.binderName; emit ".o["; emit i; emitLn "] = lean_box(0);"
        return ()
    if info.size == 0 && info.usize == 0 && info.ssize == 0 then do
      withEmitAssignment do emitCApp1 "lean_box" info.cidx
    else do
      withEmitAssignment do emitAllocCtor info
      emitCtorSetArgs decl.fvarId args

  emitReset (n : Nat) (fvarId : FVarId) : EmitM Unit := do
    emit "if("; emitCApp1 "lean_is_exclusive" fvarId; emit ")"
    withEmitBlock do
      for i in 0...n do
        emitCApp2 "lean_ctor_release" fvarId i; emitLn ";"
      withEmitAssignment do emit fvarId
    emit "else"
    withEmitBlock do
      emitCApp1 "lean_dec_ref" fvarId; emitLn ";"
      withEmitAssignment do emit "lean_box(0)"

  emitReuse (fvarId : FVarId) (info : CtorInfo) (update : Bool) (args : Array (Arg .impure)) :
      EmitM Unit := do
    emit "if("; emitCApp1 "lean_is_scalar" fvarId; emit ")"
    withEmitBlock do
      withEmitAssignment do emitAllocCtor info
    emit "else"
    withEmitBlock do
      withEmitAssignment do emit fvarId
      if update then
        emitCApp2 "lean_ctor_set_tag" decl.fvarId info.cidx; emitLn ";"
    emitCtorSetArgs decl.fvarId args

  emitOproj (i : Nat) (fvarId : FVarId) : EmitM Unit := do
    if (← read).unboxCallVars.contains fvarId then
      withEmitAssignment do
        emit fvarId; emit ".o["; emit i; emit "]"
    else
      withEmitAssignment do
        emitCApp2 "lean_ctor_get" fvarId i

  emitUproj (i : Nat) (fvarId : FVarId) : EmitM Unit := do
    if (← read).unboxCallVars.contains fvarId then
      let some cInfo := (← read).unboxKnownCtor[fvarId]? | unreachable!
      withEmitAssignment do
        emit fvarId; emit ".u["; emit (i - cInfo.size); emit "]"
    else
      withEmitAssignment do
        emitCApp2 "lean_ctor_get_usize" fvarId i

  emitSproj (n : Nat) (offset : Nat) (fvarId : FVarId) : EmitM Unit := do
    if (← read).unboxCallVars.contains fvarId then
      emit "memcpy(&"; emit decl.binderName; emit ", "; emit fvarId; emit ".s.b + "; emit offset
      emit ", sizeof("; emit decl.binderName; emitLn "));"
    else
      withEmitAssignment do
        emitCApp2 decl.type.sprojOpName fvarId (offsetExpression n offset)

  emitLeanFunReference (ty : Expr) (f : Name) : EmitM Unit := do
    let env ← getEnv
    if isSimpleGroundDecl env f then
      emit s!"((lean_object*)({← toCName f}))"
    else if isClosedTermName env f then
      let cname ← toCName f
      let cnameRef := s!"&{cname}"
      let tokenRef := s!"&{toOnceTokenName cname}"
      let initName ← toCInitName f
      emitCApp3 ty.closedTermReadOpName cnameRef tokenRef initName
    else
      emitCName f

  emitFap (fn : Name) (args : Array (Arg .impure)) : EmitM Unit := do
    let some sig ← getImpureSignature? fn | unreachable!
    let ps := sig.params
    withEmitAssignment do
      match getExternAttrData? (← getEnv) fn |>.bind (getExternEntryFor · `c) with
      | some (.standard _ cfn) =>
        let cfn := (← read).uniqRewrites[decl.fvarId]?.getD cfn
        let (_, args) :=
          ps.zip args
            |>.filter (fun (p, _) => !(p.type.isVoid || p.type.isErased))
            |>.unzip
        emit cfn; emit "("
        for h : i in 0...args.size do
          if i > 0 then emit ", "
          emit args[i]
        emit ")"
      | some (.inline _ pat) =>
        emit (expandExternPattern pat (← toStringArgs args))
      | some .opaque | none =>
        if (← read).unboxCallVars.contains decl.fvarId then
          emit (← toCName fn); emit "___unbox"
        else
          emitLeanFunReference decl.type fn
        if args.size > 0 then
          let (_, args) :=
            ps.zip args
              |>.filter (fun (p, _) => !p.type.isVoid)
              |>.unzip
          emit "("; emitArgs args; emit ")"
      | _ => throwError s!"failed to emit extern application '{fn}'"

  emitPap (fn : Name) (args : Array (Arg .impure)) : EmitM Unit := do
    let some sig ← getImpureSignature? fn | unreachable!
    let arity := sig.params.size
    withEmitAssignment do
      emitCApp3 "lean_alloc_closure" s!"(void*)({← toCName fn})" arity args.size
    for h : i in 0...args.size do
      let arg := args[i]
      emitCApp3 "lean_closure_set" decl.fvarId i arg; emitLn ";"

  emitAp (fvarId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    assert! !args.isEmpty
    if args.size > closureMaxArgs then
      withEmitBlock do
        emit "lean_object* _aargs[] = {"; emitArgs args; emitLn "};"
        withEmitAssignment do
          emitCApp3 "lean_apply_m" fvarId args.size "_aargs"
    else
      withEmitAssignment do
        emit s!"lean_apply_{args.size}("; emit fvarId; emit ", "; emitArgs args; emit ")"

  emitBox (ty : Expr) (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emitCApp1 ty.boxOpName fvarId

  emitUnbox (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emitCApp1 decl.type.unboxOpName fvarId

  emitIsShared (fvarId : FVarId) : EmitM Unit := do
    withEmitAssignment do
      emit "!"; emitCApp1 "lean_is_exclusive" fvarId

  emitLit (v : LitValue) : EmitM Unit := do
    withEmitAssignment do
      match v with
      | .uint8 v | .uint16 v | .uint32 v => emit v
      | .uint64 v => emit v; emit "ULL"
      | .usize v => emit "((size_t)"; emit v; emit "ULL)"
      | .nat v =>
        if v < UInt32.size then
          emit "lean_unsigned_to_nat("; emit v; emit "u)"
        else if v < UInt64.size then
          emit "lean_uint64_to_nat("; emit v; emit "ULL)"
        else
          emit "lean_cstr_to_nat(\""; emit v; emit "\")"
      | .str v =>
        emitCApp3 "lean_mk_string_unchecked" (quoteString v) v.utf8ByteSize v.length
      | .byteArray v =>
        emitCApp2 "lean_mk_byte_array_unchecked" (quoteBytes v) v.size
      | .float v => emit "lean_float_of_bits("; emit v; emit "ULL)"
      | .float32 v => emit "lean_float32_of_bits("; emit v; emit "U)"

  emitErased : EmitM Unit := do
    withEmitAssignment do
      emit "lean_box(0)"

  emitLhs (binderName : Name) : EmitM Unit := do
    emit binderName; emit " = "

  @[inline]
  withEmitAssignment {α : Type} (x : EmitM α) : EmitM α := do
    emitLhs decl.binderName
    let ret ← x
    emitLn ";"
    return ret

def emitTailCall (decl : LetDecl .impure) : EmitM Unit := do
  let .fap _ args := decl.value | unreachable!
  let ps ← getCurrParams
  assert! ps.size == args.size
  let ctx ← read
  if let some fallbackName := ctx.currFallbackCName then
    if !ctx.currUniqParams.isEmpty then
      let uniqAtCall := ctx.tailCallUniq[decl.fvarId]?.getD {}
      let mut needCheck : Array FVarId := #[]
      for (pIdx, _) in ctx.currUniqParams do
        if let some (Arg.fvar y) := args[pIdx]? then
          if !uniqAtCall.contains y && !needCheck.contains y then
            needCheck := needCheck.push y
      if !needCheck.isEmpty then
        emit "if (LEAN_UNLIKELY(!("
        for h : i in 0...needCheck.size do
          if i > 0 then emit " && "
          emitCApp1 "lean_is_exclusive" needCheck[i]
        emitLn "))) {"
        let (_, nonVoidArgs) := ps.zip args |>.filter (fun (p, _) => !p.type.isVoid) |>.unzip
        emit "return "; emit fallbackName; emit "("; emitArgs nonVoidArgs; emitLn ");"
        emitLn "}"
  let (ps, args) := ps.zip args |>.filter (fun (p, _) => !p.type.isVoid) |>.unzip
  if overwriteParam ps args then
    withEmitBlock do
      for h : i in 0...ps.size do
        let p := ps[i]
        let arg := args[i]!
        unless paramEqArg p arg do
          emit p.type.toCType; emit " _tmp_"; emit i; emit " = "; emit arg; emitLn ";"

      for h : i in 0...ps.size do
        let p := ps[i]
        let arg := args[i]!
        unless paramEqArg p arg do
          emit p.binderName; emit " = _tmp_"; emit i; emitLn ";"
  else
    for p in ps, arg in args do
      unless paramEqArg p arg do
        emit p.binderName; emit " = "; emit arg; emitLn ";"
  emitLn "goto _start;"
where
  /--
  Given `[p_0, ..., p_{n-1}]`, `[arg_0, ..., arg_{n-1}]`, representing the assignments
  ```
  p_0 := arg_0,
  ...
  p_{n-1} := arg_{n-1}
  ```
  Return true iff we have `(i, j)` where `j > i`, and `arg_j == p_i`.
  That is, we have
  ```
  p_i := arg_i,
  ...
  p_j := p_i, -- p_i was overwritten above
  ```
  -/
  overwriteParam (ps : Array (Param .impure)) (args : Array (Arg .impure)) : Bool := Id.run do
    for h1 : i in 0...ps.size do
      let p := ps[i]
      for h2 : j in (i+1)...args.size do
        if paramEqArg p args[j] then
          return true
    return false

  paramEqArg (p : Param .impure) (arg : Arg .impure) : Bool :=
    match arg with
    | .fvar fvarId => p.fvarId == fvarId
    | .erased => false


partial def analyzeUnboxTransfer (res : FVarId) (cInfo : CtorInfo) (code : Code .impure) :
    Std.HashSet FVarId × Std.HashSet Nat :=
  go code {} {} {} {} {}
where
  go (code : Code .impure)
      (projVar : Std.HashMap FVarId Nat)
      (seenField : Std.HashSet Nat)
      (badField : Std.HashSet Nat)
      (incReduce : Std.HashSet FVarId)
      (transferred : Std.HashSet Nat) : Std.HashSet FVarId × Std.HashSet Nat :=
    match code with
    | .let decl k =>
      match decl.value with
      | .oproj i x =>
        if x == res then
          if i < cInfo.size && !seenField.contains i then
            go k (projVar.insert decl.fvarId i) (seenField.insert i) badField incReduce transferred
          else
            go k projVar seenField (badField.insert i) incReduce transferred
        else ({}, {})
      | .uproj _ x | .sproj _ _ x =>
        if x == res then go k projVar seenField badField incReduce transferred
        else ({}, {})
      | _ => ({}, {})
    | .inc x n _ persistent k =>
      if persistent then
        go k projVar seenField badField incReduce transferred
      else if let some i := projVar[x]? then
        if !badField.contains i && !transferred.contains i && n >= 1 then
          go k projVar seenField badField (incReduce.insert x) (transferred.insert i)
        else
          go k projVar seenField badField incReduce transferred
      else if x == res then
        ({}, {})
      else
        go k projVar seenField badField incReduce transferred
    | .dec x n _ persistent _ k =>
      if x == res then
        if !persistent && n == 1 then (incReduce, transferred) else ({}, {})
      else if projVar.contains x then
        ({}, {})
      else
        go k projVar seenField badField incReduce transferred
    | .del x k =>
      if x == res then (incReduce, transferred)
      else if projVar.contains x then ({}, {})
      else go k projVar seenField badField incReduce transferred
    | _ => ({}, {})

mutual

partial def emitBasicBlock (code : Code .impure) : EmitM Unit := do
  match code with
  | .jp (k := k) .. => emitBasicBlock k
  | .let decl k =>
    if ← isTailCall code then
      emitTailCall decl
    else
      emitLetDecl decl
      if let some fnInfo := (← read).unboxCallVars[decl.fvarId]? then
        if fnInfo.ctors.size == 1 then
          let cInfo := fnInfo.ctors[0]!
          let (incRed, skipDec) := analyzeUnboxTransfer decl.fvarId cInfo k
          withReader (fun c => {
            c with
            unboxKnownCtor := c.unboxKnownCtor.insert decl.fvarId cInfo
            unboxIncReduce := incRed.fold (init := c.unboxIncReduce) fun acc x => acc.insert x
            unboxDecSkip   := c.unboxDecSkip.insert decl.fvarId skipDec
          }) (emitBasicBlock k)
          return ()
      emitBasicBlock k
  | .inc fvarId n check persistent k =>
    unless persistent do
      if (← read).unboxIncReduce.contains fvarId then
        if n > 1 then
          emitInc fvarId (n - 1) check
        withReader (fun ctx => { ctx with unboxIncReduce := ctx.unboxIncReduce.erase fvarId }) do
          emitBasicBlock k
        return ()
      else
        emitInc fvarId n check
    emitBasicBlock k
  | .dec fvarId n check persistent objs? k =>
    unless persistent do
      if let some fnInfo := (← read).unboxCallVars[fvarId]? then
        emitUnboxDec fvarId fnInfo
      else
        emitDec fvarId n check objs?
    emitBasicBlock k
  | .del fvarId k =>
    if let some fnInfo := (← read).unboxCallVars[fvarId]? then
      emitUnboxDec fvarId fnInfo
    else
      emitDel fvarId
    emitBasicBlock k
  | .setTag fvarId cidx k =>
    emitSetTag fvarId cidx
    emitBasicBlock k
  | .oset fvarId i y k =>
    emitOset fvarId i y
    emitBasicBlock k
  | .uset fvarId i y k =>
    emitUset fvarId i y
    emitBasicBlock k
  | .sset fvarId i offset y ty k =>
    emitSset fvarId i offset y ty
    emitBasicBlock k
  | .cases cs => emitCases cs
  | .return fvarId => emitReturn fvarId
  | .jmp fvarId args => emitJmp fvarId args
  | .unreach .. => emitUnreach
where
  emitInc (fvarId : FVarId) (n : Nat) (check : Bool) : EmitM Unit := do
    if n == 1 then
      let incFn := if check then "lean_inc" else "lean_inc_ref"
      emitCApp1 incFn fvarId
    else
      let incFn := if check then "lean_inc_n" else "lean_inc_ref_n"
      emitCApp2 incFn fvarId n
    emitLn ";"

  emitDec (fvarId : FVarId) (n : Nat) (check : Bool) (objs? : Option Nat) : EmitM Unit := do
    -- Anything else is unsupported at the moment
    assert! n == 1
    match objs? with
    | some objs =>
      emitCApp2 "lean_dec_ref_known" fvarId objs
    | none =>
      let decFn := if check then "lean_dec" else "lean_dec_ref"
      emitCApp1 decFn fvarId
    emitLn ";"

  emitDel (fvarId : FVarId) : EmitM Unit := do
    emitCApp1 "lean_del_object" fvarId
    emitLn ";"

  emitSetTag (fvarId : FVarId) (cidx : Nat) : EmitM Unit := do
    emitCApp2 "lean_ctor_set_tag" fvarId cidx
    emitLn ";"

  emitOset (fvarId : FVarId) (i : Nat) (y : Arg .impure) : EmitM Unit := do
    emitCApp3 "lean_ctor_set" fvarId i y
    emitLn ";"

  emitUnboxDec (fvarId : FVarId) (fnInfo : UnboxFnInfo) : EmitM Unit := do
    let ctx ← read
    let skip := ctx.unboxDecSkip[fvarId]?.getD {}
    if let some cInfo := ctx.unboxKnownCtor[fvarId]? then
      for i in 0...cInfo.size do
        unless skip.contains i do
          emit "lean_dec("; emit fvarId; emit ".o["; emit i; emitLn "]);"
    else if fnInfo.layout.hasTag then
      emit "switch ("; emit fvarId; emitLn ".tag)"
      withEmitBlock do
        for cInfo in fnInfo.ctors do
          emit "case "; emit cInfo.cidx; emitLn ":"
          for i in 0...cInfo.size do
            emit "lean_dec("; emit fvarId; emit ".o["; emit i; emitLn "]);"
          emitLn "break;"
    else if let some cInfo := fnInfo.ctors[0]? then
      for i in 0...cInfo.size do
        unless skip.contains i do
          emit "lean_dec("; emit fvarId; emit ".o["; emit i; emitLn "]);"

  emitUset (fvarId : FVarId) (i : Nat) (y : FVarId) : EmitM Unit := do
    if let some cInfo := (← read).currUnboxRetCtors[fvarId]? then
      emit fvarId; emit ".u["; emit (i - cInfo.size); emit "] = "; emit y; emitLn ";"
    else
      emitCApp3 "lean_ctor_set_usize" fvarId i y
      emitLn ";"

  emitSset (fvarId : FVarId) (i : Nat) (offset : Nat) (y : FVarId) (ty : Expr) : EmitM Unit := do
    if (← read).currUnboxRetCtors.contains fvarId then
      emit "memcpy("; emit fvarId; emit ".s.b + "; emit offset; emit ", &"; emit y
      emit ", sizeof("; emit y; emitLn "));"
    else
      emitCApp3 ty.ssetOpName fvarId (offsetExpression i offset) y
      emitLn ";"

  isIf (cs : Cases .impure) : EmitM (Option (CtorInfo × Code .impure × Code .impure)) := do
    if h : cs.alts.size = 2 then
      match cs.alts[0] with
      | .ctorAlt info k => return some (info, k, cs.alts[1].getCode)
      | _ => return none
    else
      return none

  isOneObjectCases (cs : Cases .impure) : EmitM (Option (Alt .impure × Array (Alt .impure))) := do
    if isRuntimeBuiltinType cs.typeName || cs.alts.size < 2 || (← read).unboxCallVars.contains cs.discr then
      return none
    let mut objectAlt? := none
    let mut scalarAlts := #[]
    for alt in cs.alts do
      match alt with
      | .default .. => return none
      | .ctorAlt info .. =>
        if info.isScalar then
          scalarAlts := scalarAlts.push alt
        else if info.isRef then
          if objectAlt?.isSome then return none
          objectAlt? := some alt
        else
          unreachable!

    match objectAlt? with
    | some objectAlt => return some (objectAlt, scalarAlts)
    | none => return none

  emitTag (fvarId : FVarId) : EmitM Unit := do
    if let some fnInfo := (← read).unboxCallVars[fvarId]? then
      if fnInfo.layout.hasTag then
        emit fvarId; emit ".tag"
      else if let some cInfo := fnInfo.ctors[0]? then
        emit cInfo.cidx
      else
        emit "0"
    else
      let type ← getType fvarId
      if type == ImpureType.object then
        emitCApp1 "lean_ptr_tag" fvarId
      else if type.isObj then do
        emitCApp1 "lean_obj_tag" fvarId
      else
        emit fvarId

  withCaseCtor (discr : FVarId) (cInfo? : Option CtorInfo) (body : Code .impure) (k : EmitM Unit) :
      EmitM Unit := do
    let ctx ← read
    if let some _ := ctx.unboxCallVars[discr]? then
      match cInfo? with
      | some cInfo =>
        let (incRed, skipDec) := analyzeUnboxTransfer discr cInfo body
        withReader (fun c => {
          c with
          unboxKnownCtor := c.unboxKnownCtor.insert discr cInfo
          unboxIncReduce := incRed.fold (init := c.unboxIncReduce) fun acc x => acc.insert x
          unboxDecSkip   := c.unboxDecSkip.insert discr skipDec
        }) k
      | none =>
        withReader (fun c => { c with unboxDecSkip := c.unboxDecSkip.erase discr }) k
    else
      k

  emitCases (cs : Cases .impure) : EmitM Unit := do
    let ctx ← read
    let emitSwitchCases (alts : Array (Alt .impure)) : EmitM Unit := do
      withEmitBlock do
        let alts := ensureHasDefault alts
        -- TODO: consider UB if no default?
        alts.forM fun alt => do
          match alt with
          | .ctorAlt info k =>
            emit "case "; emit info.cidx; emitLn ":"
            withCaseCtor cs.discr (some info) k (emitCode k)
          | .default k =>
            emitLn "default: ";
            withCaseCtor cs.discr none k (emitCode k)

    if let some (objAlt, scalarAlts) ← isOneObjectCases cs then
      emit "if (!"; emitCApp1 "lean_is_scalar" cs.discr; emitLn ")";
      emitCode objAlt.getCode
      emitLn "else"
      if h : scalarAlts.size = 1 then
        emitCode scalarAlts[0].getCode
      else
        emit "switch("; emitCApp1 "lean_unbox" cs.discr; emitLn ")"
        emitSwitchCases scalarAlts
    else if let some (cInfo, t, e) ← isIf cs then
      let elseCtor? : Option CtorInfo :=
        match cs.alts[1]! with
        | .ctorAlt info2 _ => some info2
        | .default _ =>
          match ctx.unboxCallVars[cs.discr]? with
          | some fnInfo =>
            if fnInfo.ctors.size == 2 then
              fnInfo.ctors.find? (·.cidx != cInfo.cidx)
            else none
          | none => none
      emit "if ("; emitTag cs.discr; emit " == "; emit cInfo.cidx; emitLn ")";
      withCaseCtor cs.discr (some cInfo) t (emitCode t)
      emitLn "else"
      withCaseCtor cs.discr elseCtor? e (emitCode e)
    else
      emit "switch("; emitTag cs.discr; emitLn ")"
      emitSwitchCases cs.alts

  emitReturn (fvarId : FVarId) : EmitM Unit := do
    emit "return "; emit fvarId; emitLn ";"

  emitJmp (fvarId : FVarId) (args : Array (Arg .impure)) : EmitM Unit := do
    let some jpDecl ← findFunDecl? (pu := .impure) fvarId | unreachable!
    let ps := jpDecl.params
    if args.size != ps.size then
      throwError "invalid jump"
    for arg in args, p in ps do
      emit p.binderName; emit " = "; emit arg; emitLn ";"
    emit "goto "; emit fvarId; emitLn ";"

  emitUnreach : EmitM Unit := do
    emitLn "lean_internal_panic_unreachable();"

partial def emitJoinPoints (code : Code .impure) : EmitM Unit := do
  match code with
  | .jp decl k =>
    emit decl.binderName; emitLn ":"
    emitCode decl.value
    emitJoinPoints k
  | .let (k := k) .. | .del (k := k) .. | .dec (k := k) .. | .inc (k := k) .. | .setTag (k := k) ..
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => emitJoinPoints k
  | .cases .. | .return .. | .jmp .. | .unreach .. => return ()

partial def emitCode (code : Code .impure) : EmitM Unit := do
  withEmitBlock do
    let declared ← declareVars code
    if declared then emitLn ""
    emitBasicBlock code
    emitJoinPoints code

end

/-! ### Static Exclusivity Propagation & Tail-Loop Uniqueness Specialization -/

def uniqMutatorName? : String → Option String
  | "lean_array_uset"        => some "lean_array_uset_uniq"
  | "lean_array_fset"        => some "lean_array_fset_uniq"
  | "lean_array_set"         => some "lean_array_set_uniq"
  | "lean_array_uswap"       => some "lean_array_uswap_uniq"
  | "lean_array_fswap"       => some "lean_array_fswap_uniq"
  | "lean_array_pop"         => some "lean_array_pop_uniq"
  | "lean_byte_array_uset"   => some "lean_byte_array_uset_uniq"
  | "lean_byte_array_fset"   => some "lean_byte_array_fset_uniq"
  | "lean_byte_array_shrink" => some "lean_byte_array_shrink_uniq"
  | "lean_float_array_uset"  => some "lean_float_array_uset_uniq"
  | "lean_float_array_fset"  => some "lean_float_array_fset_uniq"
  | "lean_float_array_set"   => some "lean_float_array_set_uniq"
  | _                        => none

def alwaysReturnsExclusiveCName : String → Bool
  | "lean_alloc_array" | "lean_mk_array" | "lean_mk_empty_array_with_capacity"
  | "lean_copy_expand_array" | "lean_copy_expand_array_nonlinear"
  | "lean_ensure_exclusive_array" | "lean_array_mark_linear"
  | "lean_array_uset" | "lean_array_fset" | "lean_array_uswap" | "lean_array_fswap"
  | "lean_array_push" | "lean_array_pop"
  | "lean_mk_empty_byte_array" | "lean_byte_array_mk" | "lean_byte_array_replicate"
  | "lean_byte_array_push" | "lean_byte_array_uset" | "lean_byte_array_fset"
  | "lean_byte_array_uset_uint16_le" | "lean_byte_array_uset_uint32_le" | "lean_byte_array_uset_uint64_le"
  | "lean_byte_array_uset_uint16_be" | "lean_byte_array_uset_uint32_be" | "lean_byte_array_uset_uint64_be"
  | "lean_byte_array_fset_uint16_le" | "lean_byte_array_fset_uint32_le" | "lean_byte_array_fset_uint64_le"
  | "lean_byte_array_fset_uint16_be" | "lean_byte_array_fset_uint32_be" | "lean_byte_array_fset_uint64_be"
  | "lean_mk_empty_float_array" | "lean_float_array_mk" | "lean_float_array_push"
  | "lean_float_array_uset" | "lean_float_array_fset"
  | "lean_sarray_ensure_exclusive" | "lean_sarray_mark_linear" => true
  | _ => false

def preservesFirstArgExclusiveCName : String → Bool
  | "lean_array_set" | "lean_array_swap" | "lean_array_shrink"
  | "lean_byte_array_set" | "lean_byte_array_shrink"
  | "lean_float_array_set" => true
  | _ => false

def preservesArgExclusivityCName : String → Bool
  | "lean_array_size" | "lean_array_usize" | "lean_array_get_size"
  | "lean_array_uget" | "lean_array_fget" | "lean_array_get"
  | "lean_array_get_borrowed" | "lean_array_uget_borrowed" | "lean_array_fget_borrowed"
  | "lean_array_is_empty"
  | "lean_sarray_size" | "lean_sarray_eq" | "lean_sarray_dec_eq"
  | "lean_byte_array_size" | "lean_byte_array_uget" | "lean_byte_array_fget"
  | "lean_byte_array_get" | "lean_byte_array_get_as_nat" | "lean_byte_array_hash"
  | "lean_byte_array_uget_uint16_le" | "lean_byte_array_uget_uint32_le" | "lean_byte_array_uget_uint64_le"
  | "lean_byte_array_uget_uint16_be" | "lean_byte_array_uget_uint32_be" | "lean_byte_array_uget_uint64_be"
  | "lean_byte_array_fget_uint16_le" | "lean_byte_array_fget_uint32_le" | "lean_byte_array_fget_uint64_le"
  | "lean_byte_array_fget_uint16_be" | "lean_byte_array_fget_uint32_be" | "lean_byte_array_fget_uint64_be"
  | "lean_float_array_size" | "lean_float_array_uget" | "lean_float_array_fget" | "lean_float_array_get"
  | "lean_is_exclusive" | "lean_is_scalar" | "lean_ptr_addr" => true
  | _ => false

def getExternStandardCName? (env : Environment) (fn : Name) : Option String :=
  match getExternAttrData? env fn |>.bind (getExternEntryFor · `c) with
  | some (.standard _ cfn) => some cfn
  | _ => none

def filterExternArgs (ps : Array (Param .impure)) (args : Array (Arg .impure)) : Array (Arg .impure) :=
  (ps.zip args).foldl (init := #[]) fun acc (p, a) =>
    if p.type.isVoid || p.type.isErased then acc else acc.push a

def killArgsFromSet (s : FVarIdSet) (args : Array (Arg .impure)) : FVarIdSet :=
  args.foldl (init := s) fun acc a =>
    match a with
    | .fvar x => acc.erase x
    | .erased => acc

def intersectFVarSets (a b : FVarIdSet) : FVarIdSet :=
  a.foldl (init := {}) fun acc x => if b.contains x then acc.insert x else acc

structure UniqAnalysisState where
  rewrites     : Std.HashMap FVarId String := {}
  tailCallUniq : Std.HashMap FVarId FVarIdSet := {}
  jpIncoming   : Std.HashMap FVarId (Array (FVarIdSet × Array (Arg .impure))) := {}

partial def analyzeUniq (currFn : Name) (code : Code .impure) (entryUniq : FVarIdSet) :
    EmitM UniqAnalysisState := do
  let (_, st) ← go code entryUniq |>.run {}
  return st
where
  go (code : Code .impure) (uniq : FVarIdSet) : StateRefT UniqAnalysisState EmitM Unit := do
    match code with
    | .let decl k =>
      if let (.fap fn _, .return r) := (decl.value, k) then
        if decl.fvarId == r && fn == currFn then
          modify fun s => { s with tailCallUniq := s.tailCallUniq.insert decl.fvarId uniq }
          return ()
      let env ← getEnv
      let uniq' ← match decl.value with
        | .fap fn args => do
          let some sig ← getImpureSignature? fn | pure (killArgsFromSet uniq args)
          match getExternStandardCName? env fn with
          | some cfn =>
            let fargs := filterExternArgs sig.params args
            if preservesArgExclusivityCName cfn then
              pure uniq
            else
              let firstUniq :=
                match (fargs[0]? : Option (Arg .impure)) with
                | some (.fvar a) =>
                  uniq.contains a && !(fargs.extract 1 fargs.size).any (· == .fvar a)
                | _ => false
              if firstUniq then
                if let some ufn := uniqMutatorName? cfn then
                  modify fun s => { s with rewrites := s.rewrites.insert decl.fvarId ufn }
              let u1 := killArgsFromSet uniq args
              if alwaysReturnsExclusiveCName cfn || (firstUniq && preservesFirstArgExclusiveCName cfn) then
                pure (u1.insert decl.fvarId)
              else
                pure u1
          | none =>
            if sig.type.isScalar && !sig.params.any (·.type.isVoid) && !isExtern env fn then
              -- Pure non-extern scalar-returning Lean functions cannot escape borrowed arguments
              -- (return value is a raw scalar and there is no IO world token).
              let nonBorrowedArgs := (sig.params.zip args).foldl (init := #[]) fun acc (p, a) =>
                if p.borrow then acc else acc.push a
              pure (killArgsFromSet uniq nonBorrowedArgs)
            else
              pure (killArgsFromSet uniq args)
        | .oproj _ _ | .uproj _ _ | .sproj _ _ _ | .isShared _ | .unbox _ | .lit _ | .erased =>
          pure uniq
        | .ctor _ args | .pap _ args =>
          pure (killArgsFromSet uniq args)
        | .reuse r _ _ args =>
          pure ((killArgsFromSet uniq args).erase r)
        | .fvar f args =>
          pure ((killArgsFromSet uniq args).erase f)
        | .reset _ x | .box _ x =>
          pure (uniq.erase x)
      go k uniq'
    | .inc x _ _ _ k =>
      go k (uniq.erase x)
    | .dec x _ _ _ _ k | .del x k =>
      go k (uniq.erase x)
    | .oset _ _ y k =>
      let uniq' := match y with | .fvar f => uniq.erase f | .erased => uniq
      go k uniq'
    | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k =>
      go k uniq
    | .cases cs =>
      for alt in cs.alts do
        go alt.getCode uniq
    | .jmp jpId args =>
      modify fun s =>
        let arr := s.jpIncoming[jpId]?.getD #[]
        { s with jpIncoming := s.jpIncoming.insert jpId (arr.push (uniq, args)) }
    | .jp decl k =>
      -- All jumps to `decl` live inside `k` (or later jps in `k`), so analyze `k` first.
      go k uniq
      let incoming := (← get).jpIncoming[decl.fvarId]?.getD #[]
      let jpUniq : FVarIdSet :=
        if incoming.isEmpty then
          {}
        else
          let first := incoming[0]!
          let base := incoming.foldl (init := first.1) fun acc (u, _) => intersectFVarSets acc u
          decl.params.size.fold (init := base) fun i _ acc =>
            let allUniq := incoming.all fun (u, args) =>
              match (args[i]? : Option (Arg .impure)) with
              | some (.fvar y) => u.contains y
              | _ => false
            if allUniq then acc.insert decl.params[i]!.fvarId else acc
      go decl.value jpUniq
    | .return _ | .unreach _ => return ()

structure TailLoopScan where
  constVars    : FVarIdSet := {}
  mutatedVars  : FVarIdSet := {}
  tailCalls    : Array (Array (Arg .impure)) := #[]
  jpConstParam : Std.HashMap FVarId (Array Bool) := {}

partial def scanTailLoop (currFn : Name) (code : Code .impure) : EmitM TailLoopScan := do
  let (_, st) ← go code |>.run {}
  return st
where
  go (code : Code .impure) : StateRefT TailLoopScan EmitM Unit := do
    match code with
    | .let decl k =>
      if let (.fap fn args, .return r) := (decl.value, k) then
        if decl.fvarId == r && fn == currFn then
          modify fun s => { s with tailCalls := s.tailCalls.push args }
          return ()
      let env ← getEnv
      match decl.value with
      | .fap fn args =>
        if args.isEmpty then
          modify fun s => { s with constVars := s.constVars.insert decl.fvarId }
        else if let some sig ← getImpureSignature? fn then
          if let some cfn := getExternStandardCName? env fn then
            if (uniqMutatorName? cfn).isSome then
              let fargs := filterExternArgs sig.params args
              if let some (Arg.fvar a) := fargs[0]? then
                modify fun s => { s with mutatedVars := s.mutatedVars.insert a }
      | .lit _ | .erased | .pap _ _ =>
        modify fun s => { s with constVars := s.constVars.insert decl.fvarId }
      | _ => pure ()
      go k
    | .jp decl k =>
      go k
      go decl.value
    | .jmp jpId args =>
      let cv := (← get).constVars
      modify fun s =>
        let cur := s.jpConstParam[jpId]?.getD (Array.replicate args.size false)
        let next := args.size.fold (init := cur) fun i _ acc =>
          let isC := match (args[i]? : Option (Arg .impure)) with | some (.fvar x) => cv.contains x | _ => true
          if i < acc.size then acc.set! i (acc[i]! || isC) else acc
        { s with jpConstParam := s.jpConstParam.insert jpId next }
    | .cases cs =>
      for alt in cs.alts do go alt.getCode
    | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .setTag (k := k) ..
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. => go k
    | .return _ | .unreach _ => return ()

def findTailLoopUniqParams (decl : Decl .impure) (code : Code .impure) :
    EmitM (Array (Nat × FVarId)) := do
  let ps := decl.params
  if ps.isEmpty || isBoxedName decl.name || decl.name == `main then
    return #[]
  let scan ← scanTailLoop decl.name code
  if scan.tailCalls.isEmpty then
    return #[]
  let mut cands : Array (Nat × FVarId) := #[]
  for h : i in 0...ps.size do
    let p := ps[i]
    if !p.borrow && p.type == ImpureType.object && scan.mutatedVars.contains p.fvarId then
      -- Check every tail call passes a non-constant `ImpureType.object` fvar at position `i`
      let mut ok := true
      for args in scan.tailCalls do
        match (args[i]? : Option (Arg .impure)) with
        | some (.fvar y) =>
          if scan.constVars.contains y then
            ok := false
          else
            let yTy ← getType y
            if yTy != ImpureType.object then
              ok := false
        | _ => ok := false
      if ok then
        cands := cands.push (i, p.fvarId)
  return cands

/-! ### Unboxed Multi-Value Struct Return Analysis & Codegen (`___unbox`) -/

def letValueMentionsFVar (v : LetValue .impure) (target : FVarId) : Bool :=
  let argHas (a : Arg .impure) : Bool :=
    match a with | .fvar x => x == target | .erased => false
  match v with
  | .ctor _ args | .fap _ args | .pap _ args => args.any argHas
  | .reuse r _ _ args => r == target || args.any argHas
  | .fvar f args => f == target || args.any argHas
  | .reset _ x | .oproj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
    x == target
  | .lit _ | .erased => false

partial def codeMentionsFVar (code : Code .impure) (target : FVarId) : Bool :=
  match code with
  | .let d k => letValueMentionsFVar d.value target || codeMentionsFVar k target
  | .jp d k => codeMentionsFVar d.value target || codeMentionsFVar k target
  | .inc x .. => x == target || codeMentionsFVar (match code with | .inc _ _ _ _ k => k | _ => unreachable!) target
  | .dec x .. => x == target || codeMentionsFVar (match code with | .dec _ _ _ _ _ k => k | _ => unreachable!) target
  | .del x k | .setTag x _ k => x == target || codeMentionsFVar k target
  | .oset x _ y k =>
    x == target || (match y with | .fvar z => z == target | .erased => false) || codeMentionsFVar k target
  | .uset x _ y k | .sset x _ _ y _ k =>
    x == target || y == target || codeMentionsFVar k target
  | .cases cs =>
    cs.discr == target || cs.alts.any (fun alt => codeMentionsFVar alt.getCode target)
  | .return x => x == target
  | .jmp _ args => args.any (fun a => match a with | .fvar z => z == target | .erased => false)
  | .unreach _ => false

structure UnboxCalleeScan where
  ctorDefs  : Std.HashMap FVarId CtorInfo := {}
  badVars   : Std.HashSet FVarId := {}
  retVars   : Array FVarId := #[]

partial def analyzeUnboxCallee (decl : Decl .impure) (code : Code .impure) :
    Option (UnboxFnInfo × Std.HashMap FVarId CtorInfo) := Id.run do
  let (_, scan) := go code |>.run {}
  if scan.retVars.isEmpty then
    return none
  let mut ctorMap : Std.HashMap Nat CtorInfo := {}
  let mut retCtors : Std.HashMap FVarId CtorInfo := {}
  for r in scan.retVars do
    if scan.badVars.contains r then
      return none
    let some info := scan.ctorDefs[r]? | return none
    if info.cidx >= 256 || info.size > 16 || info.usize > 4 || info.ssize > 32 then
      return none
    if let some prev := ctorMap[info.cidx]? then
      if prev.size != info.size || prev.usize != info.usize || prev.ssize != info.ssize then
        return none
    else
      ctorMap := ctorMap.insert info.cidx info
    retCtors := retCtors.insert r info
  let ctors := (ctorMap.toArray.map (·.2)).qsort (·.cidx < ·.cidx)
  if ctors.isEmpty || ctors.size > 8 then
    return none
  let maxObjs := ctors.foldl (fun m c => max m c.size) 0
  let maxUSize := ctors.foldl (fun m c => max m c.usize) 0
  let maxSSize := ctors.foldl (fun m c => max m c.ssize) 0
  if maxObjs == 0 && maxUSize == 0 && maxSSize == 0 then
    return none
  let layout : UnboxLayout := {
    hasTag := ctors.size > 1
    maxObjs, maxUSize, maxSSize
  }
  return some ({ layout, ctors }, retCtors)
where
  markBadArg (a : Arg .impure) : StateM UnboxCalleeScan Unit :=
    match a with
    | .fvar x => modify fun s => { s with badVars := s.badVars.insert x }
    | .erased => pure ()
  markBadVal (v : LetValue .impure) : StateM UnboxCalleeScan Unit :=
    match v with
    | .ctor _ args | .fap _ args | .pap _ args => args.forM markBadArg
    | .reuse r _ _ args => do
      modify fun s => { s with badVars := s.badVars.insert r }
      args.forM markBadArg
    | .fvar f args => do
      modify fun s => { s with badVars := s.badVars.insert f }
      args.forM markBadArg
    | .reset _ x | .oproj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x =>
      modify fun s => { s with badVars := s.badVars.insert x }
    | .lit _ | .erased => pure ()
  go (code : Code .impure) : StateM UnboxCalleeScan Unit := do
    match code with
    | .let d k =>
      if let (.fap fn _, .return r) := (d.value, k) then
        if d.fvarId == r && fn == decl.name then
          markBadVal d.value
          return ()
      match d.value with
      | .ctor info args =>
        modify fun s => { s with ctorDefs := s.ctorDefs.insert d.fvarId info }
        args.forM markBadArg
      | v => markBadVal v
      go k
    | .jp d k =>
      go d.value
      go k
    | .inc x _ _ _ k | .dec x _ _ _ _ k | .del x k | .setTag x _ k =>
      modify fun s => { s with badVars := s.badVars.insert x }
      go k
    | .oset x _ y k =>
      modify fun s => { s with badVars := s.badVars.insert x }
      markBadArg y
      go k
    | .uset _ _ y k | .sset _ _ _ y _ k =>
      -- `.uset r` / `.sset r` on the return ctor var itself is allowed! Only mark `y` bad.
      modify fun s => { s with badVars := s.badVars.insert y }
      go k
    | .cases cs =>
      modify fun s => { s with badVars := s.badVars.insert cs.discr }
      for alt in cs.alts do go alt.getCode
    | .jmp _ args =>
      args.forM markBadArg
    | .return x =>
      modify fun s => { s with retVars := s.retVars.push x }
    | .unreach _ => pure ()

partial def isNonEscapingUnboxVar (res : FVarId) (fnInfo : UnboxFnInfo)
    (knownCtor : Option CtorInfo) (code : Code .impure) : Bool :=
  match code with
  | .let d k =>
    let okHere :=
      match d.value with
      | .oproj i x =>
        if x == res then
          match knownCtor with | some c => i < c.size | none => false
        else true
      | .uproj i x =>
        if x == res then
          match knownCtor with | some c => c.size <= i && i < c.size + c.usize | none => false
        else true
      | .sproj _ off x =>
        if x == res then
          match knownCtor with | some c => off < c.ssize | none => false
        else true
      | v => !letValueMentionsFVar v res
    okHere && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .jp d k =>
    !codeMentionsFVar d.value res && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .inc x _ _ _ k =>
    x != res && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .dec x n _ persistent _ k =>
    (if x == res then !persistent && n == 1 else true) && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .del _ k =>
    isNonEscapingUnboxVar res fnInfo knownCtor k
  | .setTag x _ k =>
    x != res && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .oset x _ y k =>
    x != res && (match y with | .fvar z => z != res | .erased => true) &&
    isNonEscapingUnboxVar res fnInfo knownCtor k
  | .uset x _ y k | .sset x _ _ y _ k =>
    x != res && y != res && isNonEscapingUnboxVar res fnInfo knownCtor k
  | .cases cs =>
    if cs.discr == res then
      if cs.alts.size == 2 then
        match cs.alts[0]!, cs.alts[1]! with
        | .ctorAlt c0 k0, .ctorAlt c1 k1 =>
          let ok0 := fnInfo.ctors.any (fun c => c.cidx == c0.cidx && c.size == c0.size && c.usize == c0.usize && c.ssize == c0.ssize)
          let ok1 := fnInfo.ctors.any (fun c => c.cidx == c1.cidx && c.size == c1.size && c.usize == c1.usize && c.ssize == c1.ssize)
          ok0 && ok1 && isNonEscapingUnboxVar res fnInfo (some c0) k0 && isNonEscapingUnboxVar res fnInfo (some c1) k1
        | .ctorAlt c0 k0, .default k1 =>
          let ok0 := fnInfo.ctors.any (fun c => c.cidx == c0.cidx && c.size == c0.size && c.usize == c0.usize && c.ssize == c0.ssize)
          let c1? := if fnInfo.ctors.size == 2 then fnInfo.ctors.find? (·.cidx != c0.cidx) else none
          ok0 && isNonEscapingUnboxVar res fnInfo (some c0) k0 && isNonEscapingUnboxVar res fnInfo c1? k1
        | _, _ => false
      else
        cs.alts.all fun alt =>
          match alt with
          | .ctorAlt ci ki =>
            let ok := fnInfo.ctors.any (fun c => c.cidx == ci.cidx && c.size == ci.size && c.usize == ci.usize && c.ssize == ci.ssize)
            ok && isNonEscapingUnboxVar res fnInfo (some ci) ki
          | .default ki =>
            isNonEscapingUnboxVar res fnInfo none ki
    else
      cs.alts.all fun alt => isNonEscapingUnboxVar res fnInfo knownCtor alt.getCode
  | .return x => x != res
  | .jmp _ args => args.all (fun a => match a with | .fvar z => z != res | .erased => true)
  | .unreach _ => true

partial def collectCallerUnboxSites (currFn : Name) (unboxFns : NameMap UnboxFnInfo)
    (code : Code .impure) : Std.HashMap FVarId UnboxFnInfo :=
  go code {}
where
  go (code : Code .impure) (acc : Std.HashMap FVarId UnboxFnInfo) : Std.HashMap FVarId UnboxFnInfo :=
    match code with
    | .let d k =>
      let isTail :=
        match d.value, k with
        | .fap fn _, .return r => d.fvarId == r && fn == currFn
        | _, _ => false
      let acc :=
        if isTail then acc
        else
          match d.value with
          | .fap fn _ =>
            match unboxFns.find? fn with
            | some fnInfo =>
              let initCtor := if fnInfo.ctors.size == 1 then fnInfo.ctors[0]? else none
              if isNonEscapingUnboxVar d.fvarId fnInfo initCtor k then
                acc.insert d.fvarId fnInfo
              else acc
            | none => acc
          | _ => acc
      go k acc
    | .jp d k => go k (go d.value acc)
    | .cases cs => cs.alts.foldl (init := acc) fun a alt => go alt.getCode a
    | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .setTag (k := k) ..
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. => go k acc
    | .return _ | .jmp _ _ | .unreach _ => acc

partial def collectCalledFn (code : Code .impure) (target : FVarId) (acc : NameSet) : NameSet :=
  match code with
  | .let d k =>
    if d.fvarId == target then
      match d.value with
      | .fap fn _ => acc.insert fn
      | _ => acc
    else collectCalledFn k target acc
  | .jp d k => collectCalledFn k target (collectCalledFn d.value target acc)
  | .cases cs => cs.alts.foldl (init := acc) fun a alt => collectCalledFn alt.getCode target a
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .setTag (k := k) ..
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. => collectCalledFn k target acc
  | .return _ | .jmp _ _ | .unreach _ => acc

def collectModuleUnboxFns : EmitM (NameMap UnboxFnInfo) := do
  let env ← getEnv
  let decls ← getLocalDecls
  let mut cands : NameMap UnboxFnInfo := {}
  for decl in decls do
    if decl.params.isEmpty || isBoxedName decl.name || decl.name == `main ||
       hasInitAttr env decl.name || isSimpleGroundDecl env decl.name ||
       (getExportNameFor? env decl.name).isSome || (getExternNameFor env `c decl.name).isSome then
      continue
    if let .code code := decl.value then
      if let some (fnInfo, _) := analyzeUnboxCallee decl code then
        cands := cands.insert decl.name fnInfo
  if cands.isEmpty then
    return {}
  -- Keep only functions that have at least one non-escaping intra-module caller!
  let mut used : NameSet := {}
  for decl in decls do
    if let .code code := decl.value then
      let sites := collectCallerUnboxSites decl.name cands code
      for (fv, _) in sites do
        used := collectCalledFn code fv used
  let mut result : NameMap UnboxFnInfo := {}
  for (fn, info) in cands do
    if used.contains fn then
      result := result.insert fn info
  return result

def emitUnboxTypedefsAndForwardDecls : EmitM Unit := do
  let unboxFns := (← read).unboxFns
  if unboxFns.isEmpty then return ()
  emitLn "#include <string.h>"
  let mut seenLayouts : Std.HashSet UnboxLayout := {}
  for (_, info) in unboxFns do
    unless seenLayouts.contains info.layout do
      seenLayouts := seenLayouts.insert info.layout
      let l := info.layout
      emitLn "typedef struct {"
      if l.hasTag then emitLn "  uint8_t tag;"
      if l.maxObjs > 0 then emitLn s!"  lean_object* o[{l.maxObjs}];"
      if l.maxUSize > 0 then emitLn s!"  size_t u[{l.maxUSize}];"
      if l.maxSSize > 0 then
        emitLn s!"  union \{ uint64_t _align; uint8_t b[{l.maxSSize}]; } s;"
      emitLn s!"} {l.cTypeName};"
  for decl in (← getLocalDecls) do
    if let some info := unboxFns.find? decl.name then
      let baseName ← toCName decl.name
      let nonVoidPs := paramsWithoutVoid decl.params
      emit "static "; emit info.layout.cTypeName; emit " "; emit baseName; emit "___unbox("
      nonVoidPs.size.forM fun i _ => do
        if i > 0 then emit ", "
        emit nonVoidPs[i].type.toCType
      emitLn ");"

def emitBoxOneCtor (cInfo : CtorInfo) : EmitM Unit := do
  if cInfo.size == 0 && cInfo.usize == 0 && cInfo.ssize == 0 then
    emit "return lean_box("; emit cInfo.cidx; emitLn ");"
  else
    emit "lean_object* _o = lean_alloc_ctor("; emit cInfo.cidx; emit ", "; emit cInfo.size; emit ", "
    emit (ctorScalarSizeExpression cInfo.usize cInfo.ssize); emitLn ");"
    for i in 0...cInfo.size do
      emit "lean_ctor_set(_o, "; emit i; emit ", _ur.o["; emit i; emitLn "]);"
    for j in 0...cInfo.usize do
      emit "lean_ctor_set_usize(_o, "; emit (cInfo.size + j); emit ", _ur.u["; emit j; emitLn "]);"
    if cInfo.ssize > 0 then
      emit "memcpy(((uint8_t*)lean_ctor_obj_cptr(_o)) + "; emit (offsetExpression (cInfo.size + cInfo.usize) 0)
      emit ", _ur.s.b, "; emit cInfo.ssize; emitLn ");"
    emitLn "return _o;"

def emitDecl (decl : Decl .impure) : EmitM Unit := do
  let env ← getEnv
  if hasInitAttr env decl.name || isSimpleGroundDecl env decl.name then
    return ()
  match decl.value with
  | .extern .. => return ()
  | .code code =>
    let baseName ← toCName decl.name
    let ps := decl.params
    let unboxFns := (← read).unboxFns
    let callSites := collectCallerUnboxSites decl.name unboxFns code
    let baseVarTypes := callSites.fold (init := {}) fun acc fv info =>
      acc.insert fv info.layout.cTypeName
    let uniqParams ← findTailLoopUniqParams decl code
    let baseUniqAnalysis ← analyzeUniq decl.name code {}

    if let some fnInfo := unboxFns.find? decl.name then
      if let some (_, retCtors) := analyzeUnboxCallee decl code then
        let varTypes := retCtors.fold (init := baseVarTypes) fun acc fv _ =>
          acc.insert fv fnInfo.layout.cTypeName
        let nonVoidPs := paramsWithoutVoid ps
        let unboxName := baseName ++ "___unbox"
        let unboxUniqName := unboxName ++ "___uniq"
        let hasUniqSpec ← do
          if uniqParams.isEmpty then
            pure false
          else
            let entrySet := uniqParams.foldl (init := {}) fun acc (_, fv) => acc.insert fv
            let uniqAnalysis ← analyzeUniq decl.name code entrySet
            if uniqAnalysis.rewrites.size > baseUniqAnalysis.rewrites.size then
              -- 1a. Emit `static <structName> <baseName>___unbox___uniq(...)` (BOTH unboxed return AND hoisted exclusivity!)
              emit "static "; emit fnInfo.layout.cTypeName; emit " "; emit unboxUniqName; emit "("
              nonVoidPs.size.forM fun i _ => do
                if i > 0 then emit ", "
                let p := nonVoidPs[i]
                emit p.type.toCType; emit " "; emit p.binderName
              emit ")"
              withEmitBlock do
                emitLn "_start:"
                withReader (fun ctx => {
                  ctx with
                  currFn := decl.name
                  currParams := ps
                  uniqRewrites := uniqAnalysis.rewrites
                  currUniqParams := uniqParams
                  tailCallUniq := uniqAnalysis.tailCallUniq
                  currFallbackCName := some unboxName
                  currUnboxRetLayout? := some fnInfo.layout
                  currUnboxRetCtors := retCtors
                  unboxCallVars := callSites
                  unboxVarCType := varTypes
                }) do
                  emitCode code
              pure true
            else
              pure false
        -- 1b. Emit `static <structName> <baseName>___unbox(...)`
        emit "static "; emit fnInfo.layout.cTypeName; emit " "; emit unboxName; emit "("
        nonVoidPs.size.forM fun i _ => do
          if i > 0 then emit ", "
          let p := nonVoidPs[i]
          emit p.type.toCType; emit " "; emit p.binderName
        emit ")"
        withEmitBlock do
          if hasUniqSpec then
            emit "if (LEAN_LIKELY("
            for h : i in 0...uniqParams.size do
              if i > 0 then emit " && "
              emitCApp1 "lean_is_exclusive" uniqParams[i].2
            emitLn ")) {"
            emit "return "; emit unboxUniqName; emit "("
            for h : i in 0...nonVoidPs.size do
              if i > 0 then emit ", "
              emit nonVoidPs[i].binderName
            emitLn ");"
            emitLn "}"
          emitLn "_start:"
          withReader (fun ctx => {
            ctx with
            currFn := decl.name
            currParams := ps
            uniqRewrites := baseUniqAnalysis.rewrites
            currUnboxRetLayout? := some fnInfo.layout
            currUnboxRetCtors := retCtors
            unboxCallVars := callSites
            unboxVarCType := varTypes
          }) do
            emitCode code
        -- 2. Emit thin exported boxing wrapper `LEAN_EXPORT lean_object* <baseName>(...)`
        emit "LEAN_EXPORT "; emit decl.type.toCType; emit " "; emit baseName; emit "("
        nonVoidPs.size.forM fun i _ => do
          if i > 0 then emit ", "
          let p := nonVoidPs[i]
          emit p.type.toCType; emit " "; emit p.binderName
        emit ")"
        withEmitBlock do
          emit fnInfo.layout.cTypeName; emit " _ur = "; emit unboxName; emit "("
          nonVoidPs.size.forM fun i _ => do
            if i > 0 then emit ", "
            emit nonVoidPs[i].binderName
          emitLn ");"
          if fnInfo.layout.hasTag then
            emitLn "switch (_ur.tag)"
            withEmitBlock do
              for cInfo in fnInfo.ctors do
                emit "case "; emit cInfo.cidx; emitLn ":"
                withEmitBlock do emitBoxOneCtor cInfo
              emitLn "default: lean_internal_panic_unreachable();"
          else
            emitBoxOneCtor fnInfo.ctors[0]!
        return ()

    let uniqCName := baseName ++ "___uniq"
    let hasUniqSpec ← do
      if uniqParams.isEmpty then
        pure false
      else
        let entrySet := uniqParams.foldl (init := {}) fun acc (_, fv) => acc.insert fv
        let uniqAnalysis ← analyzeUniq decl.name code entrySet
        if uniqAnalysis.rewrites.size > baseUniqAnalysis.rewrites.size then
          emit "static "; emit decl.type.toCType; emit " "; emit uniqCName; emit "("
          let nonVoidPs := paramsWithoutVoid ps
          nonVoidPs.size.forM fun i _ => do
            if i > 0 then emit ", "
            let p := nonVoidPs[i]
            emit p.type.toCType; emit " "; emit p.binderName
          emit ")"
          withEmitBlock do
            emitLn "_start:"
            withReader (fun ctx => {
              ctx with
              currFn := decl.name
              currParams := ps
              uniqRewrites := uniqAnalysis.rewrites
              currUniqParams := uniqParams
              tailCallUniq := uniqAnalysis.tailCallUniq
              currFallbackCName := some baseName
              unboxCallVars := callSites
              unboxVarCType := baseVarTypes
            }) do
              emitCode code
          pure true
        else
          pure false
    if ps.isEmpty then
      emit "static "
    else
      -- make the symbol visible to the interpreter for native execution
      emit "LEAN_EXPORT "

    emit decl.type.toCType; emit " "

    if ps.isEmpty then
      emitCInitName decl.name
      emit "(void)"
    else
      emit baseName
      emit "("
      let nonVoidPs := paramsWithoutVoid ps
      if nonVoidPs.size > closureMaxArgs && isBoxedName decl.name then
        emit "lean_object** _args"
      else
        nonVoidPs.size.forM fun i _ => do
          if i > 0 then emit ", "
          let p := nonVoidPs[i]
          emit p.type.toCType; emit " "; emit p.binderName
      emit ")"

    withEmitBlock do
      if ps.size > closureMaxArgs && isBoxedName decl.name then
        ps.size.forM fun i _ => do
          let p := ps[i]
          emit "lean_object* "; emit p.binderName; emit " = _args["; emit i; emitLn "];"
      if hasUniqSpec then
        emit "if (LEAN_LIKELY("
        for h : i in 0...uniqParams.size do
          if i > 0 then emit " && "
          emitCApp1 "lean_is_exclusive" uniqParams[i].2
        emitLn ")) {"
        let nonVoidPs := paramsWithoutVoid ps
        emit "return "; emit uniqCName; emit "("
        for h : i in 0...nonVoidPs.size do
          if i > 0 then emit ", "
          emit nonVoidPs[i].binderName
        emitLn ");"
        emitLn "}"
      -- goto marker for tail recursion
      emitLn "_start:"
      withReader (fun ctx => {
        ctx with
        currFn := decl.name
        currParams := ps
        uniqRewrites := baseUniqAnalysis.rewrites
        unboxCallVars := callSites
        unboxVarCType := baseVarTypes
      }) do
        emitCode code

def emitFns : EmitM Unit := do
  (← getLocalDecls).forM go
where
  go (decl : Decl .impure) : EmitM Unit := do
    let decl ← decl.internalize (uniqueIdents := true)
    try
      emitDecl decl
    catch err =>
      throwError m!"{err.toMessageData}\ncompiling:\n{decl.name}"

def withErrRet (emitIORes : EmitM Unit) : EmitM Unit := do
  emit "res = "; emitIORes; emitLn ";"
  emitLn "if (lean_io_result_is_error(res)) return res;"

def emitMarkPersistent (decl : Decl .impure) : EmitM Unit := do
  if decl.type.isObj then
    emitCApp1 "lean_mark_persistent" (← toCName decl.name); emitLn ";"

def emitDeclInit (decl : Decl .impure) (isBuiltin : Bool) : EmitM Unit := do
  let env ← getEnv
  if (isBuiltin && isIOUnitBuiltinInitFn env decl.name) || isIOUnitInitFn env decl.name then
    withErrRet do
      emitCName decl.name; emit "()"
    emitLn "lean_dec_ref(res);"
  else if decl.params.isEmpty then
    if let some initFn := (guard isBuiltin *> getBuiltinInitFnNameFor? env decl.name) <|> getInitFnNameFor? env decl.name then
      withErrRet do
        emitCName initFn; emit "()"
      emitCName decl.name
      if decl.type.isScalar then
        emitLn <| " = " ++ decl.type.unboxOpName ++ "(lean_io_result_get_value(res));"
      else
        emitLn " = lean_io_result_get_value(res);"
        emitMarkPersistent decl
      emitLn "lean_dec_ref(res);"
    else if !(isClosedTermName env decl.name || isSimpleGroundDecl env decl.name) then
      emitCName decl.name; emit " = "; emitCInitName decl.name; emitLn "();"
      emitMarkPersistent decl

/--
Emits the module initializer for the given phases. Across all phases, the initializers of a module
reference those of every direct import, so its native code cannot be loaded without theirs;
outside of stage 0, `runInitAttrs` relies on this to skip looking up initializers of modules
importing interpreted ones.
-/
def emitInitFn (phases : IRPhases) : EmitM Unit := do
  let env ← getEnv
  let impInitFns ← env.imports.filterMapM fun imp => do
    if phases != .all && imp.isMeta != (phases == .comptime) then
      return none
    let some idx := env.getModuleIdx? imp.module
      | throwError "(internal) import without module index" -- should be unreachable
    let pkg? := env.getModulePackageByIdx? idx
    let fn := mkModuleInitializationFunctionName (phases := if phases == .all then .all else if imp.isMeta then .runtime else phases) imp.module pkg?
    emitLn s!"lean_object* {fn}(uint8_t builtin);"
    return some fn
  -- Every module initializes the runtime for itself so that external users of a Lean library do
  -- not have to. Modules using the `Lean` package call the full `lean_initialize` instead as
  -- module visibility can hide such an import from downstream modules (including the final
  -- executable's root); the `Lean` modules themselves are initialized by `lean_initialize` and so
  -- must not call it themselves.
  let modName ← getModName
  let leanInitFn? :=
    if phases == .comptime then
      none
    else if usesModuleFrom env `Lean && !(`Lean).isPrefixOf modName then
      some "lean_initialize"
    else
      some "lean_initialize_runtime_module"
  if let some fn := leanInitFn? then
    emitLn s!"void {fn}();"
  let initialized := s!"_G_{mkModuleInitializationPrefix phases}initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := phases)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  if let some fn := leanInitFn? then
    emitLn s!"{fn}();"
  impInitFns.forM fun fn => do
    withErrRet do
      emit s!"{fn}(builtin)"
    emitLn "lean_dec_ref(res);"
  for decl in (← getLocalDecls) do
    if phases == .all || (phases == .comptime) == isMarkedMeta env decl.name then
      emitDeclInit decl (isBuiltin := phases != .comptime)
  emitLn "return lean_io_result_mk_ok(lean_box(0));"
  emitLn "}"

/-- Init function used before phase split under module system, keep for compatibility. -/
def emitLegacyInitFn : EmitM Unit := do
  let env ← getEnv
  let impInitFns ← env.imports.filterMapM fun imp => do
    let some idx := env.getModuleIdx? imp.module
      | throwError "(internal) import without module index" -- should be unreachable
    let pkg? := env.getModulePackageByIdx? idx
    let fn := mkModuleInitializationFunctionName imp.module pkg?
    emitLn s!"lean_object* {fn}(uint8_t builtin);"
    return some fn
  let initialized := s!"_G_initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := .all)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  impInitFns.forM fun fn => do
    withErrRet do
      emit s!"{fn}(builtin)"
    emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .runtime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .comptime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  emitLn s!"return {← getModInitFn (phases := .all)}(builtin);"
  emitLn "}"

def emitMainFnIfNeeded : EmitM Unit := do
  if let some mainFn ← hasMainFn then
    emitMainFn mainFn
where
  hasMainFn : EmitM (Option (Decl .impure)) := do
    return (← getLocalDecls).find? (·.name == `main)

  emitMainFn (decl : Decl .impure) : EmitM Unit := do
    let .code .. := decl.value | throwError "Expected Lean function declaration as `main`"
    let ps := decl.params
    if ps.size != 1 && ps.size != 2 then
      throwError "invalid main function, incorrect arity when generating code"
    let env ← getEnv
    emitLns [
      "char ** lean_setup_args(int argc, char ** argv);",
      "#if defined(WIN32) || defined(_WIN32)",
      "#include <windows.h>",
      "#endif",
      "lean_object* run_main(int argc, char ** argv) {"
    ]
    if ps.size == 2 then
      emitLns [
        "    lean_object* in = lean_box(0);",
        "    int i = argc;",
        "    while (i > 1) {",
        "      lean_object* n;",
        "      i--;",
        "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
        "      in = n;",
        "    }"
      ]
      emitLn <| "    return " ++ leanMainFn ++ "(in);"
    else
      emitLn <| "    return " ++ leanMainFn ++ "();"
    emitLns [
      "}",
      "int main(int argc, char ** argv) {",
      "#if defined(WIN32) || defined(_WIN32)",
      "  SetErrorMode(SEM_FAILCRITICALERRORS);",
      "  SetConsoleOutputCP(CP_UTF8);",
      "#endif",
      "  lean_object* res;",
      "  argv = lean_setup_args(argc, argv);",
      s!"  res = {← getModInitFn (phases := if env.header.isModule then .runtime else .all)}(1 /* builtin */);",
      "  lean_io_mark_end_initialization();",
      "  if (lean_io_result_is_ok(res)) {",
      "    lean_dec_ref(res);",
      "    lean_init_task_manager();",
      "    res = lean_run_main(&run_main, argc, argv);",
      "  }"
    ]
    -- `IO _`
    let retTy := env.find? `main |>.get! |>.type |>.getForallBody
    -- either `UInt32` or `(P)Unit`
    let retTy := retTy.appArg!
    let hasExitCode := retTy.isConstOf ``UInt32
    -- finalize at least the task manager to avoid leak sanitizer false positives from tasks outliving the main thread
    emitLns [
      "  lean_finalize_task_manager();",
      "  if (lean_io_result_is_ok(res)) {",
      "    int ret = " ++ if hasExitCode then "lean_unbox_uint32(lean_io_result_get_value(res));" else "0;",
      "    lean_dec_ref(res);",
      "    lean_finalize_for_exit_with_code(ret);",
      "    return ret;",
      "  } else {",
      "    lean_io_result_show_error(res);",
      "    lean_dec_ref(res);",
      "    lean_finalize_for_exit_with_code(1);",
      "    return 1;",
      "  }"]
    emitLn "}"

def emitFileFooter : EmitM Unit :=
  emitLns [
   "#ifdef __cplusplus",
   "}",
   "#endif"
  ]

def main : EmitM Unit := do
  emitFileHeader
  let unboxFns ← collectModuleUnboxFns
  withReader (fun ctx => { ctx with unboxFns }) do
    emitUnboxTypedefsAndForwardDecls
    emitFnDecls
    emitFns
  if (← getEnv).header.isModule then
    emitInitFn (phases := .runtime)
    emitInitFn (phases := .comptime)
    emitLegacyInitFn
  else
    emitInitFn (phases := .all)
  emitMainFnIfNeeded
  emitFileFooter

public def emitCForDecls (modName : Name) (decls : Array Name) : CoreM String := do
  let (localDecls, otherModuleDecls) ← collectUsedDecls decls
  let env ← getEnv
  let indexMap := getImpureDeclIndices env decls
  let localDecls := localDecls.qsort fun l r => indexMap[l.name]! < indexMap[r.name]!
  let (_, { buf, .. }) ←
    main
      |>.run { localDecls, otherModuleDecls, modName }
      |>.run {}
      |>.run (phase := .impure)
  return buf

public def emitC (modName : Name) : CoreM String := do
  emitCForDecls modName (← getLocalImpureDecls)

end Lean.Compiler.LCNF
