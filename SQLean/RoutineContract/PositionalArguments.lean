import SQLean.RoutineContract.UnknownArguments

/-! Ordinary positional calls to an installed SQL routine. The input
vector describes the call before trailing defaults, CALL output removal
and variadic packing. The existing body checker still receives exactly
one argument per pg_proc input, including a single packed array. -/
namespace SQLean.RoutineContract.PositionalArguments
open Advanced SelectContract UnknownArguments
open Lean (Json toJson)

/-- Only CALL has a position for each pure OUT parameter. -/
def slots (r : Routine) :=
  if r.result == .procedure then r.arguments else inputArgs r

def variadic (r : Routine) := (slots r).any (·.mode == .variadic)

/-- PostgreSQL must be given at least one expanded variadic argument.
An explicit VARIADIC array belongs to the separate packed profile. -/
def acceptsCount (r : Routine) (n : Nat) :=
  n + r.defaults.length >= (slots r).length && (variadic r || n <= (slots r).length)

theorem tail_positive (h : acceptsCount r n = true) (noDefaults : r.defaults = [])
    (required : (slots r).length = k + 1) : 0 < n - k := by
  have lower := (Bool.and_eq_true_iff.mp h).1
  simp [noDefaults,required] at lower
  omega

abbrev Raw := List (Option ScalarType)

private def stored? : Advanced.Expr → Option (Option ScalarType)
  | .null => some none
  | .literal (.bool _) => some (some .bool)
  | .cast (.literal (.text _)) ⟨.text,[]⟩ => some (some .text)
  | _ => none

/-- The stored expression belongs to the declaration position, which
can differ from its input ordinal when a function has OUT parameters. -/
def complete? (r : Routine) (raw : Raw) : Option Raw := do
  let mut actuals := []
  let mut used := 0
  for (arg,i) in r.arguments.zipIdx do
    if arg.mode == .output then
      if r.result == .procedure then
        guard (raw[used]? == some none)
        used := used + 1
    else
      if let some t := raw[used]? then
        actuals := t :: actuals
        used := used + 1
      else
        let (_,expr) ← r.defaults.find? (·.1 == i)
        actuals := (← stored? expr) :: actuals
  guard (used == raw.length)
  return actuals.reverse

def element (common : Bool) : RoutineArgument :=
  ⟨none,⟨.named none (if common then "anycompatible" else "anyelement"),[]⟩,.input⟩

/-- One polymorphic family for a variadic declaration. All fixed
positions are ordinary types or element positions of the same family. -/
def variadicFamily? (r : Routine) : Option Bool := do
  -- An INOUT argument is also an input. A pure OUT argument would
  -- shift the written prefix and needs a separate expansion rule.
  guard (r.defaults.isEmpty && (r.result != .procedure || r.arguments.all (·.mode != .output)))
  let inputs := inputArgs r
  let last ← inputs.getLast?
  guard (last.mode == .variadic)
  let some ⟨common,.array⟩ := polyType? last.type | none
  guard (inputs.dropLast.all fun a =>
    a.mode != .variadic && (polyType? a.type).all fun p => p == ⟨common,.element⟩)
  guard ((scalarResult? r).all fun t => (polyType? t).all (·.shape != .nonarray))
  return common

def fixed (r : Routine) := (inputArgs r).dropLast.length

/-- The expanded signature is used only for candidate resolution. -/
def expanded (r : Routine) (common : Bool) (n : Nat) : Routine :=
  {r with arguments := (inputArgs r).dropLast ++ List.replicate (n - fixed r) (element common)}

structure Expansion (r : Routine) (raw : Raw) (common : Bool) where
  form : variadicFamily? r = some common
  nonempty : 0 < raw.length - fixed r
  binding : UnknownArguments.Assignment (expanded r common raw.length)
  supplied : binding.raw = raw

def Expansion.choice (e : Expansion r raw common) :=
  if common then e.binding.common else e.binding.simple

theorem Expansion.chosen (e : Expansion r raw common) :
    Selects common (e.binding.family common) e.choice := by
  cases common
  · exact e.binding.simpleRule
  · exact e.binding.commonRule

/-- The missing array error is forced in every compatible typing. -/
theorem Expansion.no_array (e : Expansion r raw common)
    (seen : observesArray (e.binding.family common) = true) (oid : ScalarType) :
    ¬ Selects common (e.binding.family common) (.bound oid.arrayElement) :=
  fun selection => no_array_oid seen oid selection.bound_accepts

structure Packed (e : Expansion r raw common) where
  item : ScalarType
  chosen : e.choice = .bound item
  scalar : item.isArray = false
  leading : List ScalarType
  positions : ((inputArgs r).dropLast.mapM (resolve? e.binding.simple e.binding.common)) = some leading
  count : leading.length = fixed r
  instance_ : Routine
  accepted : invocationRoutine r (some (leading ++ [item.asArray])) false = .ok instance_

def Packed.types (p : Packed e) : List ScalarType := p.leading ++ [p.item.asArray]

theorem Packed.unique (p : Packed e) (q : Packed e) : p.types = q.types := by
  have head := Option.some.inj (p.positions.symm.trans q.positions)
  have last := Choice.bound.inj (p.chosen.symm.trans q.chosen)
  simp [types,head,last]

/-- Expanded null elements cannot make the packed array itself NULL.
This equality also holds when every element in the tail is NULL. -/
theorem Packed.strict (p : Packed e) {flags : List Bool} (leading : List Bool)
    (ne : flags ≠ []) :
    variadicNullAction? p.instance_ leading (.expanded flags) =
    variadicNullAction? p.instance_ leading (.packed false) := by
  cases flags with
  | nil => contradiction
  | cons => rfl

inductive Resolution (r : Routine) (raw : Raw) where
  | ordinary (notExpanded : variadic r = false) (types : Raw)
      (defaults : complete? r raw = some types) (count : types.length = (inputArgs r).length)
  | eliminated (common : Bool) (form : variadicFamily? r = some common)
      (conflict : UnknownArguments.Conflict (expanded r common raw.length) raw)
  | unknown (e : Expansion r raw common) (missing : e.choice = .indeterminate)
  | noArray (e : Expansion r raw common) (seen : observesArray (e.binding.family common) = true)
  | pack (e : Expansion r raw common) (p : Packed e)

def resolve (r : Routine) (raw : Raw) : Option (Resolution r raw) := do
  if plain : variadic r = false then
    match done : complete? r raw with
    | some ts =>
      if size : ts.length = (inputArgs r).length then return .ordinary plain ts done size
      none
    | none => none
  match layout : variadicFamily? r with
  | none => none
  | some common =>
    let trial := expanded r common raw.length
    if let some conflict := conflict? trial raw then return .eliminated common layout conflict
    let assignment ← assign? trial raw
    if nonempty : 0 < raw.length - fixed r then
      if actual : assignment.raw = raw then
        let e : Expansion r raw common := ⟨layout,nonempty,assignment,actual⟩
        if seen : observesArray (e.binding.family common) then return .noArray e seen
        match choice : e.choice with
        | .absent => none
        | .indeterminate => return .unknown e choice
        | .bound item =>
          if scalar : item.isArray = false then
            match positions : (inputArgs r).dropLast.mapM (resolve? e.binding.simple e.binding.common) with
            | some leading =>
              if count : leading.length = fixed r then
                match valid : invocationRoutine r (some (leading ++ [item.asArray])) false with
                | .ok inst => return .pack e ⟨item,choice,scalar,leading,positions,count,inst,valid⟩
                | .error _ => none
              none
            | none => none
          none
    none

inductive Decision (r : Routine) (raw : Raw) where
  | tooMany (limit : 100 < raw.length)
  | arity (within : raw.length ≤ 100) (missing : acceptsCount r raw.length = false)
  | applicable (within : raw.length ≤ 100) (found : acceptsCount r raw.length = true)
      (result : Resolution r raw)

def decide? (r : Routine) (raw : Raw) : Option (Decision r raw) := do
  guard (SQLDefinition.polyDefaults r && hasPolySignature r && polyResultDeducible r)
  if limit : 100 < raw.length then return .tooMany limit
  else
    if h : acceptsCount r raw.length then
      return .applicable (Nat.le_of_not_gt limit) h (← resolve r raw)
    else return .arity (Nat.le_of_not_gt limit) (by simpa using h)

def decode? (doc : Json) : Option Raw := do
  let raw ← (doc.getObjVal? "routinePositionalTypes").toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all (fun p =>
    ["tables","routinePositionalTypes","plpgsqlExpectedRecord"].contains p.1))
  let names : List (Option String) ← (Lean.fromJson? raw).toOption
  guard (raw == toJson names)
  names.mapM fun name => do
    let some s := name | return none
    let t ← readType? s
    guard (elementTypes.contains t)
    return some t

def Decision.issue : Decision r raw → Option Diagnostic
  | .tooMany .. => some ⟨"postgresql.54023","Cannot pass more than 100 arguments to a function"⟩
  | .arity .. => some ⟨"postgresql.42883","No matching routine at this positional arity"⟩
  | .applicable _ _ (.eliminated ..) => some ⟨"postgresql.42883","No candidate accepts these expanded argument types"⟩
  | .applicable _ _ (.noArray ..) => some ⟨"postgresql.42704","The expanded elements have no catalog array type"⟩
  | .applicable _ _ (.unknown ..) => some ⟨"postgresql.42804","Unresolved expanded element type"⟩
  | _ => none

/-- Keep NULL flags in fixed positions. A NULL element is placed in
the array and must never be passed on as a NULL array argument. -/
def Packed.caller {e : Expansion r raw common} (p : Packed e) : Raw :=
  (raw.take (fixed r)).zipWith (fun t v => t.map (fun _ => v)) p.leading ++ [some p.item.asArray]

theorem Packed.nonNullArray (p : Packed e) :
    p.caller.getLast? = some (some p.item.asArray) := by simp [caller]

def Decision.inputs : Decision r raw → Option Raw
  | .applicable _ _ (.ordinary _ ts ..) => some ts
  | .applicable _ _ (.pack _ p) => some p.caller
  | _ => none

theorem Decision.ready (d : Decision r raw) : d.issue = none ↔ d.inputs.isSome = true := by
  cases d with
  | applicable _ _ result => cases result <;> simp [issue,inputs]
  | _ => simp [issue,inputs]

def Decision.stage : Decision r raw → String
  | .tooMany .. => "argument-count"
  | .arity .. => "arity"
  | .applicable _ _ (.eliminated ..) => "candidate-lookup"
  | .applicable _ _ (.unknown ..) => "argument-resolution"
  | .applicable _ _ (.noArray ..) => "variadic-packing"
  | .applicable _ _ (.pack ..) => "packed"
  | .applicable _ _ (.ordinary ..) => "positional"

def labels (ts : Raw) := toJson (ts.map fun t => t.map label)

def Decision.report {r raw} (d : Decision r raw) : Json :=
  let fields := [("stage",toJson d.stage),("supplied",toJson raw.length)]
  let fields := fields ++ d.inputs.toList.map (fun ts => ("inputTypes",labels ts))
  let fields := fields ++ d.issue.toList.map (fun diag => ("sqlstate",toJson (diag.code.drop "postgresql.".length).toString))
  Json.mkObj (fields ++ match d with
    | .applicable _ _ (.pack _ p) =>
      [("variadicElements",toJson (raw.length - fixed r)),("elementType",toJson (label p.item))]
    | .applicable _ _ (.ordinary ..) =>
      [("defaultsUsed",toJson ((slots r).length - raw.length)),
       ("outputPlaceholders",toJson ((slots r).length - (inputArgs r).length))]
    | _ => [])

def conditions := [
  "The supplied declaration is installed and the sole visible candidate for this ordinary positional SQL call. The stock PostgreSQL 16.15 types, casts and argument limit apply. The array parameter of a variadic function is expanded. A null slot is an untyped SQL NULL. CALL includes NULL placeholders for pure OUT arguments."]


/-- A typed NULL participates in candidate lookup and polymorphic
specialization. Only then can a STRICT scalar call skip its body. -/
structure TypedSkip (r : Routine) where
  types : List ScalarType
  flags : List Bool
  concrete : Routine
  bound : invocationRoutine r (some types) false = .ok concrete
  behavior : FunctionBehavior
  declared : functionBehavior r = .ok behavior
  strict : behavior.strict = true
  scalar : (r.result matches .scalar _) = true
  count : flags.length = (inputArgs r).length
  hasNull : true ∈ flags

theorem TypedSkip.skipped (p : TypedSkip r) :
    nullInputAction? r p.flags = some .returnNull := by
  have scalar := p.scalar
  have result : (r.result != .procedure) = true := by
    cases h : r.result <;> simp [h] at scalar ⊢ <;> rfl
  have noSet : (effectiveResult r matches .setOf _) = false := by
    cases h : r.result <;> simp [h,effectiveResult] at scalar ⊢
  simp [nullInputAction?,p.declared,p.strict,p.count,result,p.hasNull,Except.toOption,guard]
  exact noSet

def typedSkip? (r : Routine) (doc : Json) : Option (TypedSkip r) := do
  let names : List String ← (doc.getObjValAs? (List String) "routineInvocationTypes").toOption
  let flags : List Bool ← (doc.getObjValAs? (List Bool) "routineInvocationNulls").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineInvocationTypes",toJson names),
    ("routineInvocationNulls",toJson flags)])
  guard (hasPolySignature r)
  let types ← names.mapM readType?
  guard (types.all elementTypes.contains)
  if scalar : r.result matches .scalar _ then
    if count : flags.length = (inputArgs r).length then
      if hasNull : true ∈ flags then
        match declared : functionBehavior r, bound : invocationRoutine r (some types) false with
        | .ok behavior, .ok concrete =>
          if strict : behavior.strict = true then
            return ⟨types,flags,concrete,bound,behavior,declared,strict,scalar,count,hasNull⟩
          none
        | _,_ => none
  none
end SQLean.RoutineContract.PositionalArguments
