import SQLean.PLpgSQL.PolymorphicReturn

/-! PL/pgSQL scalar subscripts used to build fresh arrays, and one
NOTICE followed by a Boolean return. The array judgment distinguishes
the ordinary element array from PostgreSQL's two vector return types. -/
namespace SQLean.PLpgSQL.PolymorphicProjection
open Advanced RoutineContract OutputShape ContainerBody
open Lean (Json toJson)

variable {r : Routine} {p : PLProgram} {α : Type}

/-- For a *scalar subscript only*, the empty vector represents the result of
reading an array of any rank other than one. This preserves the null flag of
the containing array. It is not an array cast or a flattening operation. -/
def scalarView (a : PolymorphicReturn.ArrayValue α) : ContainerBody.Vector α :=
  match a.axes with
  | [(lo,_)] => ⟨lo,a.cells⟩
  | _ => .empty

theorem scalarView_exact (a : PolymorphicReturn.ArrayValue α) (n : Int) :
    (scalarView a).index n = a.get n := by
  unfold scalarView PolymorphicReturn.ArrayValue.get
  split <;> simp_all [ContainerBody.Vector.index, ContainerBody.Vector.empty]

abbrev Inputs (r : Routine) (α : Type) :=
  Ref r (.array false) → Option (PolymorphicReturn.ArrayValue α)

def frame (args : Inputs r α) : Frame r (fun _ => α) where
  read := fun {s} x => match s with
    | .array false => (args x).map scalarView
    | _ => none
  display := fun _ _ => ""
  asText := fun _ _ => ""

theorem frame_present (args : Inputs r α) (x : Ref r (.array false)) :
    ((frame args).read x).isNone = (args x).isNone := by
  change ((args x).map scalarView).isNone = _
  simp

def indexed : Scalar r false → Bool
  | .index .. => true
  | _ => false

structure ArrayBuild (r : Routine) (p : PLProgram) where
  entry : PolymorphicEntry.Straight r p
  inputs : (inputArgs r).all (fun a => shape? a.type == some (.array false)) = true
  head : Scalar (entry.plan.routine r) false
  tail : List (Scalar (entry.plan.routine r) false)
  reads : (head :: tail).all indexed = true
  compiled : entry.program.program = [⟨.array false,.vector (.make head tail)⟩]

def array? (s : PolymorphicEntry.Straight r p) : Option (ArrayBuild r p) := do
  if inputs : (inputArgs r).all (fun a => shape? a.type == some (.array false)) then
    match hc : s.program.program with
    | [⟨.array false,.vector (.make x xs)⟩] =>
      if reads : (x::xs).all indexed then return ⟨s,inputs,x,xs,reads,hc⟩
      none
    | _ => none
  else none

def ArrayBuild.items (w : ArrayBuild r p) := w.head :: w.tail

def ArrayBuild.result (w : ArrayBuild r p) (args : Inputs r α) : ContainerBody.Vector α :=
  ⟨1,w.items.map (Scalar.run (w.entry.plan.arguments (frame args)))⟩

/-- Every selected cell is a real input subscript and is read using its
original bounds. The output includes a cell even for a NULL or missing slot. -/
theorem ArrayBuild.cell (w : ArrayBuild r p) (args : Inputs r α) (k : Nat)
    (bound : k < w.items.length) :
    ∃ (x : Ref r (.array false)) (i : Nat) (fits : i < 2147483648),
      w.items[k] = .index ⟨x.index,x.typed⟩ i fits ∧
      (w.result args).index (1 + (k : Int)) = (args x).bind (fun a => a.get i) := by
  have he : indexed w.items[k] = true := List.all_eq_true.mp w.reads _ (List.getElem_mem bound)
  have hk := (w.result args).in_bounds k
  change (w.result args).index (1 + (k : Int)) = _ at hk
  change _ = (w.items.map (Scalar.run (w.entry.plan.arguments (frame args))))[k]?.join at hk
  rw [List.getElem?_map, List.getElem?_eq_getElem bound] at hk
  cases h : w.items[k] with
  | index x i fits =>
    let slot : Ref r (.array false) := ⟨x.index,x.typed⟩
    refine ⟨slot,i,fits,rfl,?_⟩
    rw [hk,h]
    change ((args slot).map scalarView).bind (fun a => a.index i) = _
    simp only [Option.bind_map,Function.comp_def,scalarView_exact]
  | _ => rw [h] at he; contradiction

/-- The PL/pgSQL execution and the independent resolved type derivation
agree for every ordinary binding, including a local %TYPE assignment. -/
theorem ArrayBuild.total (w : ArrayBuild r p) (args : Inputs r α) (v : Binding r) :
    (w.result args).lower = 1 ∧ (w.result args).cells.length = w.items.length ∧
    PolymorphicEntry.Returns (frame args) p [⟨.array false,some (w.result args)⟩] ∧
    (∀ row, PolymorphicEntry.Returns (frame args) p row →
      row = [⟨.array false,some (w.result args)⟩]) ∧
    (outputTypes r).mapM shape? = some [.array false] ∧
    Targets (w.entry.plan.rebind v) w.entry.program.shape.items [.array (v.element false)] := by
  have result : PolymorphicEntry.Returns (frame args) p [⟨.array false,some (w.result args)⟩] := by
    refine .row w.entry.source w.entry.program.shape.source ((row_iff _ _ _).mpr ?_)
    rw [w.entry.program.extracted,w.compiled]
    rfl
  obtain ⟨row,_,only,decl,typed⟩ := w.entry.total (frame args) v
  cases only _ result
  exact ⟨rfl,List.length_map _,result,fun _ h => (only _ h).symm,decl,typed⟩

/-- The fill expansion repeats one pure read. SQL NULL is replicated
as an actual cell rather than removed from the output. -/
theorem ArrayBuild.repeated (w : ArrayBuild r p) (args : Inputs r α)
    {n : Nat} {x : Scalar (w.entry.plan.routine r) false}
    (same : w.items = List.replicate n x) :
    (w.result args).cells =
      List.replicate n (x.run (w.entry.plan.arguments (frame args))) := by
  simp [result,same]

structure Notice (r : Routine) (p : PLProgram) where
  entry : PolymorphicEntry.Selected r p
  lead : String
  tail : String
  value : Bool
  mode : entry.operation = .notice lead tail value
  arity : (inputArgs r).length = 1

inductive Build (r : Routine) (p : PLProgram) where
  | array (w : ArrayBuild r p)
  | message (w : Notice r p)

structure Certificate (r : Routine) where
  family : PolymorphicEntry.Witness r
  function : (r.result != .procedure) = true
  body : Build r family.program

def certify (r : Routine) : Option (Certificate r) := do
  let w ← PolymorphicEntry.certify r
  if fn : (r.result != .procedure) = true then
    match w.body with
    | .straight s => return ⟨w,fn,.array (← array? s)⟩
    | .selected s =>
      match h : s.operation with
      | .notice a b v =>
        if one : (inputArgs r).length = 1 then return ⟨w,fn,.message ⟨s,a,b,v,h,one⟩⟩
        none
      | _ => none
  else none

theorem Certificate.action (c : Certificate r) (flags : List Bool)
    (width : flags.length = (inputArgs r).length) :
    nullInputAction? r flags = some (if c.family.behavior.strict && flags.contains true then
      .returnNull else .enterBody) := by
  simp [nullInputAction?,guard,c.function,width,c.family.properties,Except.toOption]
  split <;> simp_all
  have single := c.family.single
  cases h : effectiveResult r <;> simp [h] at *

/-- Null flags come from the arrays, including the ones that are never
indexed. Empty and multidimensional arrays are present on entry. -/
structure Call (r : Routine) (α : Type) where
  inputs : Inputs r α
  flags : List Bool
  count : flags.length = (inputArgs r).length
  actual : ∀ x, flags[x.index]? = some (inputs x).isNone

inductive Produced (r : Routine) (p : PLProgram) (a : Call r α) :
    Option (ContainerBody.Vector α) → Prop where
  | bypass (action : nullInputAction? r a.flags = some .returnNull) : Produced r p a none
  | constructed (action : nullInputAction? r a.flags = some .enterBody)
      (result : PolymorphicEntry.Returns (frame a.inputs) p [⟨.array false,some v⟩]) :
      Produced r p a (some v)

theorem Certificate.determined (c : Certificate r) (w : ArrayBuild r c.family.program)
    (a : Call r α) (v : Binding r) :
    ∃ result, Produced r c.family.program a result ∧
      (∀ other, Produced r c.family.program a other → result = other) ∧
      result = (if c.family.behavior.strict && a.flags.contains true then
        none else some (w.result a.inputs)) := by
  have action := c.action _ a.count
  obtain ⟨_,_,ran,only,_⟩ := w.total a.inputs v
  split at action
  · rename_i skip
    refine ⟨none,.bypass action,?_,by rw [ite_eq_left skip]⟩
    intro other h
    cases h with
    | bypass => rfl
    | constructed run _ => rw [action] at run; contradiction
  · rename_i enter
    refine ⟨_,.constructed action ran,?_,by rw [ite_eq_right enter]⟩
    intro other h
    cases h with
    | bypass skip => rw [action] at skip; contradiction
    | constructed _ row =>
      have eq := only _ row
      simp at eq
      exact eq.symm

def message (w : Notice r p) (output : α → String) (arg : Option α) :
    Option (String × Bool) := do
  match ← nullInputAction? r [arg.isNone] with
  | .enterBody => (PolymorphicEntry.Operation.run α (.notice w.lead w.tail w.value)
      (arg.map output)).toOption
  | _ => none

/-- A NULL datum is distinct from a present row whose fields are all NULL.
No message is raised on a strict bypass. -/
theorem Certificate.trace (c : Certificate r) (w : Notice r c.family.program)
    (output : α → String) (x : Option α) :
    (outputTypes r).mapM shape? = some [.bool] ∧
    message w output x = (if c.family.behavior.strict && x.isNone then none else
      some (w.lead ++ (x.map output).getD "<NULL>" ++ w.tail, w.value)) := by
  have result := w.entry.agrees
  rw [w.mode] at result
  refine ⟨result,?_⟩
  unfold message
  rw [c.action _ (by simp [w.arity])]
  cases x <;> cases strict : c.family.behavior.strict <;> rfl

/-! The unusual array-like types int2vector and oidvector can resolve
anyarray but are not the array types associated with int2 and oid. An
entered constructor builds a one-based, nonempty ordinary array. The
stock PL/pgSQL assignment uses I/O coercion at the local assignment or
at RETURN. Model the necessary lexical condition for the vector's first
integer. Both vector input procedures reject an opening array brace. -/

inductive VectorType where
  | small | oid
  deriving DecidableEq, BEq

def VectorType.name : VectorType → String
  | .small => "int2vector"
  | .oid => "oidvector"

def VectorType.descriptor : VectorType → SelectContract.ScalarType
  | .small => .catalogAtom .int2vector
  | .oid => .catalogAtom .oidvector

theorem VectorType.distinct (k : VectorType) (v : Binding r) :
    v.resolve (.array false) ≠ k.descriptor := by
  cases k <;> simp [Binding.resolve,descriptor]

def VectorType.decode? : String → Option VectorType
  | "int2vector" | "pg_catalog.int2vector" => some .small
  | "oidvector" | "pg_catalog.oidvector" => some .oid
  | _ => none

def VectorType.firstPossible (_kind : VectorType) (c : Char) : Bool :=
  c.isWhitespace || c.isDigit || c == '+' || c == '-'

/-- Only the prefix is needed. A non-unit lower bound would require a
different array format and cannot arise from either constructor. -/
def arrayOutput (v : ContainerBody.Vector α) (render : List (Option α) → List Char) :
    List Char :=
  if v.lower = 1 then '{' :: render v.cells ++ ['}'] else '[' :: render v.cells

theorem ArrayBuild.incompatible (w : ArrayBuild r p) (args : Inputs r α) (k : VectorType)
    (render : List (Option α) → List Char) :
    (w.result args).cells ≠ [] ∧
    (arrayOutput (w.result args) render).head?.map k.firstPossible = some false := by
  constructor
  · simp [result,items]
  · rfl

/-- If no nullness vector was supplied the strict case remains open.
A non-strict function necessarily enters for every argument vector. -/
def bypass? (strict : Bool) (flags : Option (List Bool)) : Option Bool :=
  if strict then flags.map (·.contains true) else some false

structure VectorCall (r : Routine) where
  cert : Certificate r
  build : ArrayBuild r cert.family.program
  source : cert.body = .array build
  kind : VectorType
  types : List VectorType
  count : types.length = (inputArgs r).length
  chosen : types.head? = some kind
  agrees : types.all (· == kind) = true
  flags : Option (List Bool)
  width : flags.all (fun xs => xs.length == types.length) = true
  skipped : Bool
  known : bypass? cert.family.behavior.strict flags = some skipped

theorem VectorCall.dispatch (c : VectorCall r) (actual : List Bool)
    (arity : actual.length = (inputArgs r).length)
    (specified : ∀ flags, c.flags = some flags → actual = flags) :
    nullInputAction? r actual = some (if c.skipped then .returnNull else .enterBody) := by
  rw [c.cert.action actual arity]
  have h := c.known
  unfold bypass? at h
  split at h
  · rename_i strict
    cases eq : c.flags with
    | none => simp [eq] at h
    | some flags =>
      simp [eq] at h
      rw [specified flags eq,strict]
      simp [h]
  · rename_i ns
    simp [Bool.eq_false_iff.mpr ns,← Option.some.inj h]

theorem VectorCall.entered (c : VectorCall r) (args : Inputs r α) (actual : List Bool)
    (arity : actual.length = (inputArgs r).length)
    (specified : ∀ flags, c.flags = some flags → actual = flags)
    (run : c.skipped = false) (render : List (Option α) → List Char) :
    nullInputAction? r actual = some .enterBody ∧
    (arrayOutput (c.build.result args) render).head?.map c.kind.firstPossible = some false :=
  ⟨by simpa [run] using c.dispatch actual arity specified,
   (c.build.incompatible args c.kind render).2⟩

def vector? (r : Routine) (schema : String) : Option (VectorCall r) := do
  let c ← certify r
  match h : c.body with
  | .message _ => none
  | .array build =>
    let doc ← (Json.parse schema).toOption
    let obj ← doc.getObj?.toOption
    guard (obj.get? "tables" == some (.arr #[]) &&
      obj.toList.all fun (k,v) =>
        ["tables","routineInvocationTypes","routineInvocationNulls"].contains k ||
        (k == "rawModeVariables" && v == .arr #[]))
    let names ← (doc.getObjValAs? (List String) "routineInvocationTypes").toOption
    let types ← names.mapM VectorType.decode?
    let flags ← match obj.get? "routineInvocationNulls" with
      | none => some none
      | some v => (Lean.fromJson? (α := List Bool) v).toOption.map some
    if size : types.length = (inputArgs r).length then
      match head : types.head? with
      | some k =>
        if agree : types.all (· == k) then
          if width : flags.all (fun xs => xs.length == types.length) then
            match verdict : bypass? c.family.behavior.strict flags with
            | some skip => return ⟨c,build,h,k,types,size,head,agree,flags,width,skip,verdict⟩
            | none => none
          else none
        else none
      | none => none
    else none

def VectorCall.report (c : VectorCall r) : Json :=
  let site := if c.build.entry.plan.path == .local then "assignment" else "return"
  Json.mkObj [("type",toJson c.kind.name),("skipped",toJson c.skipped),
    ("site",toJson (if c.skipped then "strict-bypass" else site)),
    ("strict",toJson c.cert.family.behavior.strict)]

def vectorConditions := [
  "An installed PL/pgSQL function with the indicated stock vector input OIDs after argument evaluation. The optional null flags are exact. All polymorphic inputs and the output resolve to that same vector type.",
  "Stock PostgreSQL 16.15 array operations, output functions and vector input, no extra assignment casts or hooks and sufficient resources. A one-based ordinary array has a brace prefix that cannot start an integer vector."]

def Certificate.conditions (c : Certificate r) : List String :=
  ["The installed PL/pgSQL function has resolved input and result types after successful argument evaluation and compilation. Stock PostgreSQL 16.15 built-ins are unshadowed and all intermediate sizes are representable. Strict functions skip the body on a NULL input.",
   match c.body with
   | .message _ => "Each non-NULL input has an ordinary total type output function. The notice is constructed before message filtering. Client delivery is separate."
   | .array _ => "Every anyarray input and result is the ordinary array type associated with the selected element. Stock scalar subscripting at any rank. oidvector and int2vector require a separate conversion check."]

def Certificate.report (c : Certificate r) : Json :=
  let (scope,result,operation) := match c.body with
    | .array w => ("ordinary-array-bindings","anyarray",
        ContainerBody.op "array" (w.items.map Scalar.token))
    | .message w => ("all-resolved-calls","boolean",w.entry.operation.token)
  Json.mkObj [("stage","function-invocation"),("scope",toJson scope),
    ("strict",toJson c.family.behavior.strict),("operation",operation),
    ("inputs",toJson ((inputArgs r).filterMap (fun a => (shape? a.type).map label))),
    ("result",toJson result)]

end SQLean.PLpgSQL.PolymorphicProjection
