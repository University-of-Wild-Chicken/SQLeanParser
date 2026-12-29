import SQLean.RoutineContract.PolymorphicObligation

/-! Type resolution after selecting a declaration, before entering its body.
An absent type in an input slot means an untyped NULL, never a missing
argument. Unknown string literals additionally need input conversion.
The two polymorphic families are solved independently. -/
namespace SQLean.RoutineContract.UnknownArguments
open Advanced SelectContract
open Lean (Json toJson)

structure Member where
  poly : PolyType
  element : Option ScalarType

def Member.linked (m : Member) : Bool :=
  m.poly.shape == .range || m.poly.shape == .multirange

def Member.family (common : Bool) (ms : List Member) :=
  ms.filter (fun m => m.poly.compatible == common)

def needsIdentity (ms : List Member) : Bool :=
  ms.any Member.linked && !(ms.any fun m => m.linked && m.element.isSome)

inductive Choice where
  | absent
  | bound (element : ScalarType)
  | indeterminate
  deriving BEq, DecidableEq

/-- Common-type selection only considers known elements. A range fixes
its subtype even if an ordinary scalar could widen to the candidate. -/
def accepts (common : Bool) (m : Member) (t : ScalarType) : Bool :=
  m.element.all fun e => e == t ||
    (common && !m.linked && e.isArray == t.isArray && typeCategory e == typeCategory t && implicitCast e t)

def promote? (common : Bool) (ms : List Member) : Option Choice :=
  if common then
    match conditionalBase ((ms.filterMap Member.element).map fun e => .known ⟨e,true⟩) with
    | none => none
    | some t =>
      if ms.all (fun m => accepts common m t) then
        if needsIdentity ms then some .indeterminate else some (.bound t)
      else none
  else none

theorem promoted_accepts (h : promote? common ms = some (.bound t)) :
    ∀ m ∈ ms, accepts common m t = true := by
  unfold promote? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i fits
  split at h
  · cases h
  have same := Choice.bound.inj (Option.some.inj h)
  subst t
  exact List.all_eq_true.mp fits

def choose (common : Bool) (ms : List Member) : Option Choice := do
  if ms.isEmpty then return .absent
  let elements := ms.filterMap Member.element
  let some elem := elements.head? | do
    if common && !needsIdentity ms then return .bound .text
    return .indeterminate
  if elements.all (· == elem) then
    if needsIdentity ms then return .indeterminate
    return .bound elem
  promote? common ms

inductive Selects (common : Bool) (ms : List Member) : Choice → Prop where
  | empty (h : ms.isEmpty = true) : Selects common ms .absent
  | noType (h : ms.isEmpty = false) (e : (ms.filterMap Member.element).head? = none)
      (noDefault : (common && !needsIdentity ms) = false) : Selects common ms .indeterminate
  | defaultText (h : ms.isEmpty = false) (e : (ms.filterMap Member.element).head? = none)
      (defaults : (common && !needsIdentity ms) = true) : Selects common ms (.bound .text)
  | linkedMissing (h : ms.isEmpty = false) (e : (ms.filterMap Member.element).head? = some t)
      (agree : (ms.filterMap Member.element).all (· == t) = true)
      (missing : needsIdentity ms = true) : Selects common ms .indeterminate
  | known (h : ms.isEmpty = false) (e : (ms.filterMap Member.element).head? = some t)
      (agree : (ms.filterMap Member.element).all (· == t) = true)
      (ok : needsIdentity ms = false) : Selects common ms (.bound t)
  | mixed (h : ms.isEmpty = false) (e : (ms.filterMap Member.element).head? = some t)
      (different : (ms.filterMap Member.element).all (· == t) = false)
      (selected : promote? common ms = some v) : Selects common ms v

theorem Selects.complete (h : Selects common ms value) : choose common ms = some value := by
  cases h <;> simp only [choose, *, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem Selects.unique (h : Selects common ms a) (k : Selects common ms b) : a = b :=
  Option.some.inj (h.complete.symm.trans k.complete)

theorem Selects.bound_accepts (h : Selects common ms (.bound t)) :
    ∀ m ∈ ms, accepts common m t = true := by
  cases h with
  | defaultText _ e _ =>
    intro m hm
    cases en : m.element with
    | none => simp [accepts, en]
    | some u =>
      have mem : u ∈ ms.filterMap Member.element := List.mem_filterMap.mpr ⟨m,hm,en⟩
      simp [List.head?_eq_none_iff.mp e] at mem
  | known _ _ agree _ =>
    intro m hm
    cases en : m.element with
    | none => simp [accepts, en]
    | some u =>
      have same := List.all_eq_true.mp agree u (List.mem_filterMap.mpr ⟨m,hm,en⟩)
      simp [accepts, en, same]
  | mixed _ _ _ selected => exact promoted_accepts selected

def select? (common : Bool) (ms : List Member) : Option {v // Selects common ms v} := do
  if h : ms.isEmpty then
    return ⟨_,.empty h⟩
  else
    match e : (ms.filterMap Member.element).head? with
    | none =>
      if d : common && !needsIdentity ms then
        return ⟨_,.defaultText (by simpa using h) e d⟩
      else return ⟨_,.noType (by simpa using h) e (by simpa using d)⟩
    | some t =>
      if a : (ms.filterMap Member.element).all (· == t) then
        if x : needsIdentity ms then return ⟨_,.linkedMissing (by simpa using h) e a x⟩
        else return ⟨_,.known (by simpa using h) e a (by simpa using x)⟩
      else
        match selected : promote? common ms with
        | some v => return ⟨_,.mixed (by simpa using h) e (by simpa using a) selected⟩
        | none => none

def stockTypes : List ScalarType :=
  [.smallInt,.int32,.int64,.numeric [],.real,.doublePrecision,.bool,.text,.date,.timestamp [],
   .timestampTZ [],.uuid,.json,.jsonb,.bytea]

private def stock (t : ScalarType) := stockTypes.contains t

/-- When a range itself fills ANYELEMENT, or is the item type of
ANYARRAY, its element identity is the range OID, not the subtype. -/
def scalarElements : List ScalarType :=
  stockTypes ++ [.catalogAtom .point,.name,.char [],.varchar [],.bit [],.varbit [],.time [],.timeTZ [],.interval []] ++
    stockRanges.flatMap fun (r,m) => [.catalogAtom r,.catalogAtom m]

/-- An array can itself fill ANYELEMENT or ANYCOMPATIBLE. The type
of an array's element is recovered only for an array formal. -/
def elementTypes : List ScalarType :=
  scalarElements ++ scalarElements.map ScalarType.asArray

/-- These input OIDs have closed implicit conversions into the fixed
scalar or array targets supported by this profile. No domain, enum or
user cast is inferred from an unknown spelling. -/
def fixedSource (actual : ScalarType) : Bool :=
  let t := actual.arrayElement
  scalarElements.contains t

/-- Check ordinary formal positions before attempting to unify either
polymorphic family. An untyped NULL can enter any fixed position. -/
def fixedConflict (a : RoutineArgument) (actual : Option ScalarType) : Bool := Id.run do
  if (polyType? a.type).isSome then return false
  let some t := actual | return false
  let some target := routineType a.type | return false
  return stock target.arrayElement && fixedSource t && !implicitCast t target

def FitsFixed (a : RoutineArgument) (actual : Option ScalarType) : Prop :=
  ∀ source target, (polyType? a.type) = none → actual = some source →
    routineType a.type = some target → implicitCast source target = true

theorem fixed_refutes (h : fixedConflict a actual = true) : ¬ FitsFixed a actual := by
  intro fits
  cases poly : polyType? a.type <;> cases actual <;> cases dst : routineType a.type <;>
    simp [fixedConflict,poly,dst] at h
  have ok := fits _ _ poly rfl dst
  simp [ok] at h

theorem no_candidate (h : ((inputArgs r).zip raw).any (fun (a,t) => fixedConflict a t) = true) :
    ¬ (∀ pair ∈ (inputArgs r).zip raw, FitsFixed pair.1 pair.2) := by
  intro all
  obtain ⟨⟨a,t⟩,mem,conflict⟩ := List.any_eq_true.mp h
  exact fixed_refutes conflict (all _ mem)

private def argument? (arg : RoutineArgument) (actual : Option ScalarType) :
    Option (Option Member) := do
  let some p := polyType? arg.type | do
    let fixed ← routineType arg.type
    guard (stock fixed.arrayElement && actual.all (fun t => fixedSource t && implicitCast t fixed))
    return none
  guard (p.shape != .enumType)
  let some t := actual | return some ⟨p,none⟩
  let elem ← match p.shape with
    | .element | .nonarray => pure t
    | .array => do
      let .array e := t | none
      pure e
    | .range => t.rangeSubtype?
    | .multirange => do
      let s ← t.singleRange?
      guard (s != t)
      s.rangeSubtype?
    | .enumType => none
  guard (elementTypes.contains elem)
  return some ⟨p,some elem⟩

/-- A shape contradiction uses an observed OID. Unknown positions
contribute no contradiction, and an unrecognized type is inconclusive. -/
def shapeConflict (arg : RoutineArgument) (actual : Option ScalarType) : Bool := Id.run do
  let some p := polyType? arg.type | return false
  let some t := actual | return false
  match p.shape with
  | .enumType => return fixedSource t
  | .array => return fixedSource t && !t.isArray
  | .nonarray => return t.isArray
  | .range => return fixedSource t && t.rangeSubtype?.isNone
  | .multirange => return fixedSource t && (t.singleRange?.isNone || t.rangeSubtype?.isSome)
  | _ => return false

/-- Exhaust every possible common element in the admitted catalog. Failure
of the directional promotion algorithm alone is insufficient evidence. -/
def noTarget (common : Bool) (ms : List Member) : Bool :=
  elementTypes.all fun t => !(ms.all fun m => accepts common m t)

theorem noElement_refutes (h : noTarget common ms = true) (ht : t ∈ elementTypes) :
    ¬ (∀ m ∈ ms, accepts common m t = true) := by
  intro fits
  have denied := List.all_eq_true.mp h t ht
  simp [List.all_eq_true.mpr fits] at denied

theorem noTarget_refutes (h : noTarget common ms = true) (ht : t ∈ stockTypes) :
    ¬ (∀ m ∈ ms, accepts common m t = true) :=
  noElement_refutes h (by simp [elementTypes,scalarElements,ht])

theorem noTarget_excludes_selection (h : noTarget common ms = true) (ht : t ∈ stockTypes) :
    ¬ Selects common ms (.bound t) :=
  fun chosen => noTarget_refutes h ht chosen.bound_accepts

def observesArray (ms : List Member) : Bool :=
  ms.any fun m => m.element.any ScalarType.isArray

/-- A known array forces an array element identity in every compatible
binding. This holds even if it is widened, such as int4[] to int8[]. -/
theorem array_forced (seen : observesArray ms = true)
    (fits : ∀ m ∈ ms, accepts common m t = true) : t.isArray = true := by
  obtain ⟨m,mem,observed⟩ := List.any_eq_true.mp seen
  have accepted := fits m mem
  cases e : m.element with
  | none => simp [e] at observed
  | some known =>
    have arr : known.isArray = true := by simpa [e] using observed
    by_cases no : t.isArray = true
    · exact no
    simp [accepts,e,arr,no] at accepted
    cases known <;> try contradiction
    cases t <;> first | rfl | cases accepted

/-- PostgreSQL uses a single array OID for all dimensions. No such OID
has a true array as its catalog element type. This refutes *every* array
identity, independently of the finite list used in noTarget. -/
theorem no_array_oid (seen : observesArray ms = true) (oid : ScalarType) :
    ¬ (∀ m ∈ ms, accepts common m oid.arrayElement = true) := by
  intro fits
  simpa using array_forced seen fits

def excludesArrays (ms : List Member) : Bool :=
  ms.any fun m => m.poly.shape == .nonarray

inductive Conflict (r : Routine) (raw : List (Option ScalarType)) where
  | fixed (h : ((inputArgs r).zip raw).any (fun (a,t) => fixedConflict a t) = true)
  | shape (h : ((inputArgs r).zip raw).any (fun (a,t) => shapeConflict a t) = true)
  | nonarray (args : List (Option Member)) (common : Bool)
      (checked : ((inputArgs r).zip raw).mapM (fun (a,t) => argument? a t) = some args)
      (seen : observesArray (Member.family common (args.filterMap id)) = true)
      (required : excludesArrays (Member.family common (args.filterMap id)) = true)
  | family (args : List (Option Member)) (common : Bool)
      (checked : ((inputArgs r).zip raw).mapM (fun (a,t) => argument? a t) = some args)
      (impossible : noTarget common (Member.family common (args.filterMap id)) = true)

def conflict? (r : Routine) (raw : List (Option ScalarType)) : Option (Conflict r raw) := do
  if h : ((inputArgs r).zip raw).any (fun (a,t) => fixedConflict a t) then return .fixed h
  if h : ((inputArgs r).zip raw).any (fun (a,t) => shapeConflict a t) then return .shape h
  match checked : ((inputArgs r).zip raw).mapM (fun (a,t) => argument? a t) with
  | some args =>
    for common in [false,true] do
      let ms := Member.family common (args.filterMap id)
      if seen : observesArray ms then
        if required : excludesArrays ms then return .nonarray args common checked seen required
    if s : noTarget false (Member.family false (args.filterMap id)) then
      return .family args false checked s
    if c : noTarget true (Member.family true (args.filterMap id)) then
      return .family args true checked c
    none
  | none => none

def resolve? (simple common : Choice) (arg : RoutineArgument) : Option ScalarType := do
  let some p := polyType? arg.type | routineType arg.type
  let .bound t := if p.compatible then common else simple | none
  match p.shape with
  | .element | .nonarray => return t
  | .array =>
    guard (!t.isArray)
    return t.asArray
  | .range | .multirange =>
    let (single,multi) ← stockRanges.find? fun row => (ScalarType.catalogAtom row.1).rangeSubtype? == some t
    return .catalogAtom (if p.shape == .range then single else multi)
  | .enumType => none

def label (t : ScalarType) : String :=
  let name := match t.arrayElement with
    | .smallInt => "smallint"
    | .int32 => "integer"
    | .int64 => "bigint"
    | .bool => "boolean"
    | .char _ => "pg_catalog.bpchar"
    | .bit _ => "pg_catalog.bit"
    | other => typeNameLabel other.dataType.name
  name ++ if t.isArray then "[]" else ""

def readType? (s : String) : Option ScalarType := do
  let t ← (Advanced.parseDataType s).toOption
  guard (decide (DataTypeWellFormed t))
  let v ← routineType t
  -- Like decodeRoutineInvocation, validate modifiers before projecting the OID.
  return v.unmodified

structure Assignment (r : Routine) where
  raw : List (Option ScalarType)
  arguments : List (Option Member)
  positions : raw.length = (inputArgs r).length
  checked : ((inputArgs r).zip raw).mapM (fun (a,t) => argument? a t) = some arguments
  simple : Choice
  common : Choice
  simpleRule : Selects false (Member.family false (arguments.filterMap id)) simple
  commonRule : Selects true (Member.family true (arguments.filterMap id)) common

private theorem checked_fits {a : RoutineArgument} {actual : Option ScalarType}
    (checked : argument? a actual = some m) : FitsFixed a actual := by
  rintro source target plain rfl typed
  cases impossible : implicitCast source target with
  | true => rfl
  | false => simp [argument?,plain,typed,impossible,guard] at checked; contradiction

private theorem checked_positions (xs : List (RoutineArgument × Option ScalarType))
    (checked : xs.mapM (fun (a,t) => argument? a t) = some args) :
    ∀ pair ∈ xs, FitsFixed pair.1 pair.2 := by
  induction xs generalizing args with
  | nil => simp
  | cons x xs ih =>
    cases pos : argument? x.1 x.2 <;>
      cases tail : xs.mapM (fun (a,t) => argument? a t) <;>
        simp [List.mapM_cons,pos,tail] at checked
    intro pair member
    rcases List.mem_cons.mp member with rfl|mem
    · exact checked_fits pos
    · exact ih tail pair mem

/-- Every successful assignment excludes fixed-position lookup failures,
irrespective of the choices made for the two polymorphic families. -/
theorem Assignment.no_fixed_conflict (a : Assignment r) :
    ((inputArgs r).zip a.raw).any (fun (arg,t) => fixedConflict arg t) = false := by
  cases h : ((inputArgs r).zip a.raw).any (fun (arg,t) => fixedConflict arg t) with
  | false => rfl
  | true => exact False.elim (no_candidate h (checked_positions _ a.checked))

/-- JSON null type slots are evaluated SQL NULLs. For a strict scalar
SQL routine one such argument suppresses body execution. The ordinary
polymorphic lookup and return type resolution must have succeeded first. -/
structure Skips (a : Assignment r) : Prop where
  unknown : none ∈ a.raw
  skipped : nullInputAction? r (a.raw.map Option.isNone) = some .returnNull

/-- The nullness of every other actual argument may vary independently.
Only the argument count and the presence of one NULL are needed. -/
theorem Skips.all_images {a : Assignment r} (proof : Skips a) {flags : List Bool}
    (arity : flags.length = a.raw.length) (present : true ∈ flags) :
    nullInputAction? r flags = some .returnNull := by
  have mapped : true ∈ a.raw.map Option.isNone :=
    List.mem_map.mpr ⟨none,proof.unknown,rfl⟩
  have call := proof.skipped
  simp only [nullInputAction?,List.length_map,arity,
    List.contains_iff_mem.mpr present,List.contains_iff_mem.mpr mapped] at call ⊢
  exact call

def skips? (a : Assignment r) : Option (PLift (Skips a)) := do
  guard (r.body matches .quoted _ | .quotedCommands _)
  guard (r.result matches .scalar _)
  if unknown : a.raw.any Option.isNone then
    if skip : nullInputAction? r (a.raw.map Option.isNone) = some .returnNull then
      return ⟨⟨by
        obtain ⟨actual,inRaw,isNull⟩ := List.any_eq_true.mp unknown
        simpa [Option.isNone_iff_eq_none.mp isNull] using inRaw,skip⟩⟩
  none

def assign? (r : Routine) (raw : List (Option ScalarType)) : Option (Assignment r) := do
  if n : raw.length = (inputArgs r).length then
    match h : ((inputArgs r).zip raw).mapM (fun (a,t) => argument? a t) with
    | some ms =>
      let simple ← select? false (Member.family false (ms.filterMap id))
      let common ← select? true (Member.family true (ms.filterMap id))
      return ⟨raw,ms,n,h,simple.val,common.val,simple.property,common.property⟩
    | _ => none
  none

/-- A sole unknown argument supplies no enum OID. Generic consistency
rejects this candidate before the ordinary family unification step. -/
def enumCandidate (r : Routine) :=
  (inputArgs r).map (fun a => polyType? a.type) == [some ⟨false,.enumType⟩]

def Assignment.family (a : Assignment r) (common : Bool) :=
  Member.family common (a.arguments.filterMap id)

/-- A lone OUT argument of a function is the scalar result. Multiple
fields are resolved later, when constructing the output descriptor. -/
def scalarResult? (r : Routine) : Option DataType := do
  match r.result with
  | .scalar t | .setOf t => return t
  | .inferredOutput | .table _ =>
    let [arg] := outputArgs r | none
    return arg.type
  | _ => none

def nonarrayResult (r : Routine) (common : Bool) : Bool :=
  ((scalarResult? r).bind polyType?) == some ⟨common,.nonarray⟩

/-- The array type can be demanded by a packed input (including an
unknown), a return type, or a field of a polymorphic OUT descriptor. -/
def needsArray (r : Routine) (common outputs : Bool) : Bool :=
  let slot := fun t => polyType? t == some ⟨common,.array⟩
  ((inputArgs r).any fun a => slot a.type) || (scalarResult? r).any slot ||
    (outputs && (outputArgs r).any fun a => slot a.type)

/-- A missing simple element blocks common-type selection. With a
known element, an unresolved range only fails later, during substitution. -/
def noSimpleElement (a : Assignment r) : Bool :=
  a.simple == .indeterminate && !(a.family false).any (·.element.isSome)

/-- In enforce_generic_type_consistency, a compatible array input or
scalar result is resolved before the range checks. Unknown simple inputs
are then visited in declaration order. OUT descriptors come last. -/
def demandsArray (a : Assignment r) (common : Bool) : Bool :=
  if noSimpleElement a then false
  else if common then
    needsArray r true (a.simple != .indeterminate && a.common != .indeterminate)
  else if a.common == .indeterminate then false
  else if a.simple == .indeterminate then
    let first := (a.family false).find? fun m =>
      m.element.isNone && (m.linked || m.poly.shape == .array)
    first.any (·.poly.shape == .array)
  else needsArray r false true

inductive Decision (r : Routine) where
  | rejected (raw : List (Option ScalarType)) (n : raw.length = (inputArgs r).length)
      (reason : Conflict r raw)
  | noEnum (h : enumCandidate r = true)
  | nonarray (a : Assignment r) (common : Bool) (restricted : nonarrayResult r common = true)
      (seen : observesArray (a.family common) = true)
  | missingArray (a : Assignment r) (common : Bool)
      (demand : demandsArray a common = true) (seen : observesArray (a.family common) = true)
  | failure (a : Assignment r) (h : (a.simple == .indeterminate || a.common == .indeterminate) = true)
  | resolved (a : Assignment r) (types : List ScalarType) (specialized : Routine)
      (slots : (inputArgs r).mapM (resolve? a.simple a.common) = some types)
      (accepted : invocationRoutine r (some types) false = .ok specialized)

def decide? (r : Routine) (doc : Json) : Option (Decision r) := do
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all (fun p =>
    ["tables","routineInvocationTypes","plpgsqlExpectedRecord"].contains p.1))
  let raw ← obj.get? "routineInvocationTypes"
  let names : List (Option String) ← (Lean.fromJson? raw).toOption
  guard (raw == toJson names && hasPolySignature r && polyResultDeducible r)
  let types ← names.mapM fun name => match name with
    | none => some none
    | some s => some <$> readType? s
  if types == [none] then
    if h : enumCandidate r then return .noEnum h
  let unknown := names.any Option.isNone
  -- Keep the existing fully typed diagnostics for numeric OID conflicts.
  guard (unknown || !bindingConflict r (some (types.filterMap id)))
  if n : types.length = (inputArgs r).length then
    if let some reason := conflict? r types then return .rejected types n reason
  guard (unknown || types.any (·.any ScalarType.isArray))
  let a ← assign? r types
  -- Simple result constraints precede compatible array lookup. The
  -- compatible result constraint follows its array and range checks.
  if restricted : nonarrayResult r false then
    if seen : observesArray (a.family false) then return .nonarray a false restricted seen
  if demand : demandsArray a true then
    if seen : observesArray (a.family true) then return .missingArray a true demand seen
  if !noSimpleElement a && a.common != .indeterminate then
    if restricted : nonarrayResult r true then
      if seen : observesArray (a.family true) then return .nonarray a true restricted seen
  if demand : demandsArray a false then
    if seen : observesArray (a.family false) then return .missingArray a false demand seen
  guard unknown
  if h : a.simple == .indeterminate || a.common == .indeterminate then return .failure a h
  match slots : (inputArgs r).mapM (resolve? a.simple a.common) with
  | none => none
  | some ts =>
    guard (ts.mapM (fun t => readType? (label t)) == some ts)
    match ok : invocationRoutine r (some ts) false with
    | .ok instance_ => return .resolved a ts instance_ slots ok
    | _ => none

def Decision.report : Decision r → Json
  | .rejected _ _ reason =>
    let family := match reason with
      | .fixed _ => "fixed"
      | .shape _ | .nonarray .. => "shape"
      | .family _ common .. => if common then "compatible" else "simple"
    Json.mkObj [("sqlstate","42883"),("stage","candidate-lookup"),("family",family)]
  | .noEnum _ => Json.mkObj [("sqlstate","42883"),("stage","candidate-lookup"),("family","enum")]
  | .nonarray _ common .. => Json.mkObj [("stage","argument-resolution"),("sqlstate","42804"),
      ("family",if common then "compatible" else "simple")]
  | .missingArray _ common .. => Json.mkObj [("stage","argument-resolution"),("sqlstate","42704"),
      ("family",if common then "compatible" else "simple")]
  | .failure a _ => Json.mkObj [("sqlstate","42804"),("stage","argument-resolution"),
      ("family",if noSimpleElement a || a.common != .indeterminate then "simple" else "compatible")]
  | .resolved _ ts _ _ _ => Json.mkObj [("stage","argument-resolution"),("sqlstate","00000"),
      ("resolvedTypes",toJson (ts.map label))]

def conditions : List String :=
  ["The installed declaration is the sole visible candidate before type checking under PostgreSQL 16.15 stock type identities. Inputs are in declaration order including any packed variadic array. A null type entry denotes SQL NULL before coercion. All other argument types are already known."]

end SQLean.RoutineContract.UnknownArguments
