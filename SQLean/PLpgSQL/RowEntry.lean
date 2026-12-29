import SQLean.InitialCatalog.SignatureObligation
import SQLean.PLpgSQL.BodyDefect
import SQLean.PLpgSQL.BodyEffects
import SQLean.RoutineContract.Spec
import SQLean.InitialCatalog.Creation
import SQLean.PLpgSQL.BodyTransfer

/-!
A named composite result can block the invocation context even when all
arguments are scalar and fully typed. The theorem here quantifies over
all supplied relation and standalone composite descriptors. It does not
infer successful creation or the behavior of the body from a descriptor.
-/
namespace SQLean.PLpgSQL.RowEntry
open Advanced RoutineContract
open Lean (Json toJson)

private def scalarInput (a : RoutineArgument) : Bool :=
  !a.name.any (fun n => n.startsWith "$") && (routineType a.type).isSome

private theorem bindInputs (catalog : Catalog) (caller : Caller)
    (xs : List (RoutineArgument × Nat)) (ctx : Context)
    (ready : xs.all (fun a => scalarInput a.1) = true) :
    ∃ bound, xs.foldlM (plInput? catalog caller) ctx = some bound ∧
      bound.catalog = ctx.catalog ∧ bound.compositeTypes = ctx.compositeTypes := by
  induction xs generalizing ctx with
  | nil => exact ⟨ctx,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨arg,i⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at ready
    obtain ⟨first,rest⟩ := ready
    simp only [scalarInput, Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at first
    obtain ⟨free,ty,known⟩ := first
    simp [List.foldlM_cons, plInput?, free, known]
    exact ih _ rest

structure Header (r : Routine) where
  target : Name
  many : Bool
  shape : r.result = if many then .setOf ⟨.named none target,[]⟩ else .scalar ⟨.named none target,[]⟩
  nonScalar : routineType ⟨.named none target,[]⟩ = none
  notRecord : target ≠ "record"
  noTrigger : triggerKind? r = none
  noOutput : outputArgs r = []
  regular : arrayPolymorphic r = false
  behavior : FunctionBehavior
  legal : functionBehavior r = .ok behavior
  ready : (allArgs r).zipIdx.all (fun a => scalarInput a.1) = true

theorem Header.inputs {r} (h : Header r) (catalog : Catalog) (caller : Caller) :
    ∃ ctx, plInputs? r catalog caller = some ctx ∧
      ctx.catalog = catalog ∧ ctx.compositeTypes = caller.compositeTypes := by
  simp [plInputs?, withPLInputs, h.regular, h.legal]
  exact bindInputs catalog caller _ _ h.ready

theorem Header.result {r} (h : Header r) (caller : Caller) (input : Context) :
    plResults? r caller input =
      (input.compositeRow? none h.target).map fun columns =>
        {input with rowResult := some (.named columns), rowSet := h.many} := by
  cases many : h.many <;> cases lookup : input.compositeRow? none h.target <;>
    simp [plResults?, h.noTrigger, h.noOutput, h.shape, many, h.nonScalar, h.notRecord, lookup]

/-- This is the full existing context builder. No witness catalog is
substituted for the arbitrary caller. The only remaining failure is a
missing, ambiguous or non-concrete result descriptor. -/
theorem Header.context {r} (h : Header r) (catalog : Catalog) (caller : Caller) :
    ∃ input, plInputs? r catalog caller = some input ∧
      plContext? r catalog caller =
        (tableRow? (catalog ++ caller.compositeTypes) none h.target).map fun columns =>
          {input with rowResult := some (.named columns), rowSet := h.many} := by
  obtain ⟨ctx,bound,cat,types⟩ := h.inputs catalog caller
  refine ⟨ctx,bound,?_⟩
  rw [plContext_staged, bound, Option.bind_some, h.result]
  simp only [Context.compositeRow?, cat, types]

theorem Header.iff_descriptor {r} (h : Header r) (catalog : Catalog) (caller : Caller) :
    (∃ ctx, plContext? r catalog caller = some ctx) ↔
    (∃ columns, tableRow? (catalog ++ caller.compositeTypes) none h.target = some columns) := by
  obtain ⟨_,_,eq⟩ := h.context catalog caller
  rw [eq]
  cases tableRow? (catalog ++ caller.compositeTypes) none h.target <;> simp

/-- Supplying the descriptor recovers the typed result context, including
the distinction between one row and a set of rows. -/
theorem Header.instantiate {r} (h : Header r) (catalog : Catalog) (caller : Caller)
    (columns : List SelectContract.OutputColumn)
    (supplied : tableRow? (catalog ++ caller.compositeTypes) none h.target = some columns) :
    ∃ ctx, plContext? r catalog caller = some ctx ∧
      ctx.rowResult = some (.named columns) ∧ ctx.rowSet = h.many := by
  obtain ⟨input,_,step⟩ := h.context catalog caller
  rw [supplied] at step
  exact ⟨_,step,rfl,rfl⟩

/-- The judgment identifies an actual unresolved result type. Every
ordinary input must already resolve on the same path. -/
private def header? (r : Routine) (name : Name) (many : Bool)
    (shape : r.result = if many then .setOf ⟨.named none name,[]⟩ else .scalar ⟨.named none name,[]⟩) :
    Option (Header r) := do
    if named : name ≠ "record" then
      match scalar : routineType ⟨.named none name,[]⟩, trigger : triggerKind? r,
          outputs : outputArgs r, regular : arrayPolymorphic r, legal : functionBehavior r,
          ready : (allArgs r).zipIdx.all (fun a => scalarInput a.1) with
      | none, none, [], false, .ok behavior, true =>
        return ⟨name,many,shape,scalar,named,trigger,outputs,regular,behavior,legal,ready⟩
      | _, _, _, _, _, _ => none
    else none

open BodyTransfer
open SelectContract (OutputColumn ScalarType)

/-- Anonymous rows are checked by position. Named assignment and casts
instead coerce each attribute. Varchar width counts characters, not bytes.
The caller supplies legal PostgreSQL widths and ordinary UTF8 strings. -/
inductive Label where
  | varchar
  | text
  | limited (width : Nat)

structure Descriptor where
  wide : Bool
  label : Label

def Descriptor.columns (d : Descriptor) : List OutputColumn :=
  let t : ScalarType := match d.label with
    | .varchar => .varchar []
    | .text => .text
    | .limited width => .varchar [width]
  [⟨"x",⟨if d.wide then .int64 else .int32,true⟩,none⟩,⟨"y",⟨t,true⟩,t.defaultCollation⟩]

def plain : Descriptor := ⟨false,.varchar⟩

def Descriptor.matchesAnonymous (d : Descriptor) :=
  rowResultAccepts (.named d.columns) plain.columns

theorem Descriptor.exact (d : Descriptor) :
    d.matchesAnonymous = true ↔ d = plain := by
  constructor
  · intro h
    rcases d with ⟨wide,label⟩
    cases wide <;> cases label <;> first | rfl | contradiction
  · intro h
    rw [h]
    rfl

inductive Conversion where
  | assignment
  | explicitCast
  | anonymous

def conversion (r : Routine) : Conversion :=
  match r.body with
  | .plpgsql (.declared [.scalar _] _ _) => .assignment
  | .plpgsql (.returnValue (.cast ..) _) => .explicitCast
  | _ => .anonymous

private def narrow (row : PairValue) (width : Nat) : PairValue :=
  {row with label := (row.label.take width).toString}

private def coerce (d : Descriptor) (explicitCast : Bool) (row : PairValue) :
    Except String PairRows := do
  let .limited width := d.label | return [some row]
  -- Assignment permits truncation only when the discarded characters
  -- are all spaces. An explicit cast truncates to the declared width.
  unless explicitCast || (row.label.drop width).toString.toList.all (· == ' ') do throw "22001"
  return [some (narrow row width)]

def Descriptor.run (d : Descriptor) (mode : Conversion) (plan : PairPlan) :
    Except String PairRows :=
  match plan,mode with
  | .typed row,.assignment => coerce d false row
  | .typed row,.explicitCast => coerce d true row
  | .typed _,.anonymous | .loop ..,_ =>
    if d.matchesAnonymous then plan.run else .error "42804"
  | _,_ => plan.run

/-- The prior value transfer is exactly the unrestricted int4/varchar
instance. A successful input binding alone cannot justify it. -/
theorem recover (mode : Conversion) (plan : PairPlan) :
    plain.run mode plan = plan.run := by
  cases mode <;> cases plan <;> rfl

theorem anonymous_iff (d : Descriptor) (row : PairValue) :
    d.run .anonymous (.typed row) = .ok [some row] ↔ d = plain := by
  rw [← d.exact]
  cases h : d.matchesAnonymous <;> simp [Descriptor.run, h, PairPlan.run]

theorem cast_vs_assignment (wide : Bool) (row : PairValue) (width : Nat)
    (truncates : (row.label.drop width).toString.toList.all (· == ' ') = false) :
    let d : Descriptor := ⟨wide,.limited width⟩
    d.run .assignment (.typed row) = .error "22001" ∧
      d.run .explicitCast (.typed row) = .ok [some (narrow row width)] := by
  simp only [Descriptor.run, coerce, truncates]
  exact ⟨rfl,rfl⟩

/-- Retain the existing value and effect witnesses. These establish
which declarations use a row, without treating scalar domains as rows. -/
inductive Use (r : Routine) where
  | pair (proof : PairProof r)
      (compatible : PairResult proof.plan (plain.run (conversion r) proof.plan))
  | scan (proof : ScanProof r)
  | conflict (proof : ConflictProof r)
  | stream (proof : BodyEffects.StreamProof r)
  | mismatch (block : PLProgram) (body : r.body = .plpgsql block)
      (scalar : BodyDefect.ReturnsInteger block)

private def use? (r : Routine) : Option (Use r) := do
  if let some p := pairProof? r then
    return .pair p (by rw [recover]; exact p.execution)
  if let some p := scanProof? r then return .scan p
  if let some p := conflictProof? r then return .conflict p
  if let some p := BodyEffects.streamProof? r then return .stream p
  guard (r.arguments.isEmpty && (r.result matches .scalar _))
  match body : r.body with
  | .plpgsql block =>
    let ⟨p⟩ ← BodyDefect.integer? block
    return .mismatch block body p
  | _ => none

/-- Body evaluation under a supplied descriptor is independent of whether
this declaration can be registered in the fresh database. -/
structure Plan (r : Routine) where
  header : Header r
  use : Use r

def plan? (r : Routine) : Option (Plan r) := do
  let h ← match shape : r.result with
    | .scalar ⟨.named none name,[]⟩ => header? r name false shape
    | .setOf ⟨.named none name,[]⟩ => header? r name true shape
    | _ => none
  let usage ← use? r
  return ⟨h,usage⟩

abbrev Refusal (source : String) (r : Routine) := InitialCatalog.SignatureObligation.Rejected source r

structure Certificate (source : String) (r : Routine) where
  refusal : Refusal source r
  header : Header r
  known : r.arguments.all (fun a => a.mode == .input &&
    (LanguageRoutineContract.typeOid refusal.initial a.type).isOk) = true
  missing : LanguageRoutineContract.typeOid refusal.initial ⟨.named none header.target,[]⟩ = .error (.sql "42704")
  blocked : plContext? r [] {} = none
  exact : ∀ catalog caller, (∃ ctx, plContext? r catalog caller = some ctx) ↔
    (∃ cs, tableRow? (catalog ++ caller.compositeTypes) none header.target = some cs)
  use : Use r

def certify? (source : String) (r : Routine) : Option (Certificate source r) := do
  let refusal ← InitialCatalog.SignatureObligation.refusal? source r
  let ⟨h,usage⟩ ← plan? r
  match known : r.arguments.all (fun a => a.mode == .input &&
      (LanguageRoutineContract.typeOid refusal.initial a.type).isOk),
      missing : LanguageRoutineContract.typeOid refusal.initial ⟨.named none h.target,[]⟩,
      blocked : plContext? r [] {} with
  | true, .error (.sql "42704"), none =>
    return ⟨refusal,h,known,missing,blocked,h.iff_descriptor,usage⟩
  | _, _, _ => none


private def layouts : List Descriptor :=
  [false,true].flatMap fun wide =>
    [.varchar,.text,.limited 7,.limited 3].map (fun label => ⟨wide,label⟩)

private def caller (target : Name) (d : Descriptor) : Caller :=
  let fields := d.columns.map fun c => ({name := c.name, type := c.type.base.dataType} : Column)
  {compositeTypes := [{name := target, schema := some "public", columns := fields}]}

/-- Every illustrative descriptor actually constructs an entry context
through the standalone composite path. No table has been invented. -/
structure Example {r} (h : Header r) (d : Descriptor) : Type where
  selected : tableRow? (caller h.target d).compositeTypes none h.target = some d.columns
  entry : ∃ ctx, plContext? r [] (caller h.target d) = some ctx ∧
      ctx.rowResult = some (.named d.columns) ∧ ctx.rowSet = h.many

private def example? {r} (h : Header r) (d : Descriptor) : Option (Example h d) :=
  if selected : tableRow? (caller h.target d).compositeTypes none h.target = some d.columns then
    some ⟨selected,h.instantiate [] (caller h.target d) d.columns selected⟩
  else none

private def output (r : Routine) (p : PairProof r) (d : Descriptor) : Json :=
  let label := match d.label with
    | .text => "text"
    | .varchar => "varchar"
    | .limited width => "varchar(" ++ toString width ++ ")"
  let types := [if d.wide then "bigint" else "integer",label]
  let result := match d.run (conversion r) p.plan with
    | .ok rows => [("sqlstate",toJson "00000"),("rows",toJson rows)]
    | .error code => [("sqlstate",toJson code)]
  Json.mkObj (("types",toJson types) :: result)

private def details {r} (use : Use r) : String × List (String × Json) :=
  match use with
  | .pair p _ =>
    let mode := match conversion r with
      | .assignment => "typed-assignment"
      | .explicitCast => "explicit-cast"
      | .anonymous => "positional"
    ("row-literal",[("coercion",toJson mode),("descriptorCases",toJson (layouts.map (output r p)))])
  | .scan _ => ("scan",[])
  | .conflict _ => ("conflict",[])
  | .stream _ => ("stream",[])
  | .mismatch .. => ("scalar-mismatch",[])

def Certificate.report? {source : String} {r : Routine} (cert : Certificate source r) : Option Json := do
  let (rule,fields) := details cert.use
  if let .pair .. := cert.use then
    for d in layouts do
      let some _ := example? cert.header d | none
  let inputs ← r.arguments.zipIdx.mapM fun (a,i) => do
    let oid ← (LanguageRoutineContract.typeOid cert.refusal.initial a.type).toOption
    return Json.mkObj [("position",toJson (i+1)),("name",toJson a.name),("typeOid",toJson oid)]
  let conditions := [
    "Fresh PostgreSQL 16.15 has all input types but lacks this named result type. The original signature fails before execution.",
    "For the named-row interpretation, the context builder succeeds exactly when one visible table or standalone composite supplies a concrete ordered descriptor. This equivalence is about the invocation context only.",
    "Registration, language validation, privileges, statement bindings and runtime effects require separate evidence."] ++
    if rule == "row-literal" then
      ["Each descriptor case assumes entry under stock PL/pgSQL with exactly those two unconstrained live fields, UTF8, stock casts and operators and no interfering hooks. Varchar limits are in characters."]
    else []
  let common : List (String × Json) := [
    ("kind","row-entry"),("stage","plpgsql-invocation-context"),("rule",toJson rule),
    ("evidence","declarative-derivation"),("routine",toJson r.name),
    ("registration",Json.mkObj [("sqlstate","42704"),("missingType",toJson cert.header.target)]),
    ("inputs",toJson inputs),("returnsSet",toJson cert.header.many),
    ("conditions",toJson conditions),
    ("obligations",toJson ["registered-declaration","unique-visible-row-descriptor",
      "concrete-field-types","body-and-call-bindings"])]
  return Json.mkObj (common ++ fields)

def report? (source : String) (stmt : Advanced.Statement) : Option Json := do
  let .routine r := stmt | none
  (← certify? source r).report?

end SQLean.PLpgSQL.RowEntry
