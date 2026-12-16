import SQLean.RoutineContract.Invocation

/-!
Open invocation judgments for quoted SQL with polymorphic parameters.
A type substitution stands for the types *after* argument resolution.
The resolver and caller still have to supply a legal substitution, pack
VARIADIC, and agree on any anonymous record fields. The proposition below
is about every substitution satisfying those premises. It never treats
a finite set of accepted calls as evidence for an arbitrary caller.
-/
namespace SQLean.RoutineContract.PolymorphicObligation
open Advanced SelectContract OutputShape
open Lean (Json toJson)

inductive Program (r : Routine) where
  | projection (w : PolymorphicFamily.Projection.Witness r)
      (shape : OutputShape.Witness r) (cells : SymbolicBody.Witness r)
  | scalar (shape : OutputShape.Witness r) (cells : SymbolicBody.Witness r)
  | container (cells : ContainerBody.Witness r)
  | discard (shape : Guarded.Witness r) (cells : SymbolicBody.Witness r)
      (drops : SymbolicBody.discardResult r = true)
  | guarded (w : GuardedBody.Certificate r)
  | maximum (w : Invocation.Packed.Certificate r)
  | defaultText (w : Invocation.TextDefault.Certificate r)
  | missing (w : Invocation.MissingRange.Certificate r)

variable {r : Routine}

def Program.results : Program r → List Shape
  | .projection _ s _ => s.shapes
  | .scalar s _ => s.shapes
  | .container w => w.shape.shapes
  | .discard s _ _ => s.outputs
  | .guarded w => w.shape.outputs
  | .maximum _ => [.elem false]
  | .defaultText w => w.result.shapes
  | .missing _ => []

def Program.requires (v : Binding r) : Program r → Prop
  | .discard s _ _ => s.need.holds v
  | .guarded w => w.shape.need.holds v
  | .maximum _ => Invocation.Packed.Supports (v.element false)
  | _ => True

/-- A supplied anonymous record descriptor is positional. An independently
typed projection does not authorize synthesizing that descriptor. -/
structure Actual (p : Program r) where
  binding : Binding r
  arguments : List ScalarType
  formal : List Shape
  record : Option (List ScalarType)
  inputs : (inputArgs r).mapM (fun a => shape? a.type) = some formal
  resolved : formal.map binding.resolve = arguments
  descriptor : anonymousSqlRecord r = true → record = some (p.results.map binding.resolve)
  required : p.requires binding

def Program.outcome (v : Binding r) : Program r → Except String (List ScalarType)
  | .missing _ => .error "42P01"
  | p => .ok (p.results.map v.resolve)

inductive Specialized (v : Binding r) : Program r → Except String (List ScalarType) → Prop where
  | projection (w : PolymorphicFamily.Projection.Witness r) (s : OutputShape.Witness r)
      (cells : SymbolicBody.Witness r)
      (typed : Targets v s.items (s.shapes.map v.resolve))
      (read : ∀ (α : Type) (σ : DataType → α),
        w.indices.map (fun i => ((PolymorphicFamily.Projection.inputTypes r).map σ)[i]?) =
          (OutputShape.outputTypes r).map (fun t => some (σ t))) :
      Specialized v (.projection w s cells) (.ok (s.shapes.map v.resolve))
  | scalar (s : OutputShape.Witness r) (cells : SymbolicBody.Witness r)
      (typed : Targets v s.items (s.shapes.map v.resolve)) :
      Specialized v (.scalar s cells) (.ok (s.shapes.map v.resolve))
  | container (w : ContainerBody.Witness r)
      (typed : Targets v w.shape.items (w.shape.shapes.map v.resolve)) :
      Specialized v (.container w) (.ok (w.shape.shapes.map v.resolve))
  | discard (s : Guarded.Witness r) (cells : SymbolicBody.Witness r)
      (drops : SymbolicBody.discardResult r = true)
      (typed : Guarded.Results v s.cols s.items (s.outputs.map v.resolve)) :
      Specialized v (.discard s cells drops) (.ok (s.outputs.map v.resolve))
  | guarded (w : GuardedBody.Certificate r)
      (typed : Guarded.Results v w.shape.cols w.shape.items (w.shape.outputs.map v.resolve)) :
      Specialized v (.guarded w) (.ok (w.shape.outputs.map v.resolve))
  | maximum (w : Invocation.Packed.Certificate r)
      (typed : Invocation.Packed.Term v w.idx (w.seed.term w.idx) (v.element false)) :
      Specialized v (.maximum w) (.ok [v.element false])
  | defaultText (w : Invocation.TextDefault.Certificate r)
      (typed : Targets v w.result.items (w.result.shapes.map v.resolve)) :
      Specialized v (.defaultText w) (.ok (w.result.shapes.map v.resolve))
  | missing (w : Invocation.MissingRange.Certificate r)
      (refuted : InitialCatalog.QueryLookup.refute? w.query = some (.noRelation w.name)) :
      Specialized v (.missing w) (.error "42P01")

theorem specialize (p : Program r) (v : Binding r) (ok : p.requires v) :
    Specialized v p (p.outcome v) := by
  cases p with
  | projection w s cells => exact .projection w s cells (s.typed v) w.exact
  | scalar s cells => exact .scalar s cells (s.typed v)
  | container w => exact .container w (w.shape.typed v)
  | discard s cells drops => exact .discard s cells drops (s.typed v ok)
  | guarded w => exact .guarded w (w.shape.typed v ok)
  | maximum w => exact .maximum w (w.typed v ok)
  | defaultText w => exact .defaultText w (w.result.typed v)
  | missing w => exact .missing w w.absent

theorem Actual.specialized {p : Program r} (a : Actual p) :
    Specialized a.binding p (p.outcome a.binding) ∧
    (∀ ts, p.outcome a.binding = .ok ts → anonymousSqlRecord r = true → a.record = some ts) := by
  refine ⟨specialize p a.binding a.required, ?_⟩
  intro ts ok anon
  rw [a.descriptor anon]
  cases p <;> simp [Program.outcome] at ok <;> rw [ok]

/-- A concrete caller witnesses binding separately. In particular, raw
input OIDs need not equal the resolved common-family OID. The same
substitution is used for the positional SQL parameters and return type. -/
structure Bound (p : Program r) (actualTypes : List ScalarType) where
  actual : Actual p
  concrete : Routine
  selected : invocationRoutine r (some actualTypes) (arrayPolymorphic r) = .ok concrete
  slots : (inputArgs concrete).mapM (fun a => routineType a.type) = some actual.arguments

theorem Bound.specialized {p : Program r} {actualTypes : List ScalarType}
    (b : Bound p actualTypes) :
    (inputArgs b.concrete).mapM (fun a => routineType a.type) =
        some (b.actual.formal.map b.actual.binding.resolve) ∧
    Specialized b.actual.binding p (p.outcome b.actual.binding) := by
  rw [b.actual.resolved]
  exact ⟨b.slots,b.actual.specialized.1⟩

/-- Failed argument resolution cannot produce a bound instance. -/
theorem unbound {p : Program r} {ts : List ScalarType} {e : PolyError}
    (failed : invocationRoutine r (some ts) (arrayPolymorphic r) = .error e) :
    ¬ Nonempty (Bound p ts) := by
  rintro ⟨b⟩
  have h := b.selected
  rw [failed] at h
  contradiction

/-- A plain FROM item must resolve before a SELECT target can use
a named parameter. The missing-relation proof is independent of both
the spelling of a parameter and the element type chosen by the caller. -/
private def missingRange (r : Routine) : Option (Invocation.MissingRange.Certificate r) := do
  match source : r.body with
  | .quoted [.query q] =>
    let .select stmt := q.body | none
    guard (q.ctes.isEmpty && !q.recursive && (stmt.source matches some (.table _ _ [] _)))
    match absent : InitialCatalog.QueryLookup.refute? q with
    | some (.noRelation n) => return ⟨q,n,source,absent⟩
    | _ => none
  | _ => none

private def compile (r : Routine) : Option (Program r) := do
  guard (r.typeColumns.isEmpty && r.writtenTypes.isEmpty && signatureNamesValid r &&
    agreesWithOutputs r)
  guard (r.arguments.all fun a => a.mode != .variadic ||
    (polyType? a.type).any (·.shape == .array))
  if let some p := PolymorphicFamily.Projection.certify r then
    return .projection p (← OutputShape.certify r) (← SymbolicBody.certify r)
  if let some w := Invocation.Packed.certify? r then return .maximum w
  if let some w := Invocation.TextDefault.certify? r then return .defaultText w
  if let some w := missingRange r then return .missing w
  if let some cells := SymbolicBody.certify r then
    if drops : SymbolicBody.discardResult r then
      return .discard (← Guarded.certify r) cells drops
    return .scalar (← OutputShape.certify r) cells
  if let some cells := ContainerBody.certify r then return .container cells
  return .guarded (← GuardedBody.certify r)

structure Certificate (source : String) (stmt : Advanced.Statement) where
  routine : Routine
  linked : (stmt == .routine routine) = true
  raw : PostgresScript.DeferredBody source routine
  deducible : polyResultDeducible routine = true
  defaults : SQLDefinition.polyDefaults routine = true
  settings : SQLDefinition.safeSettings routine = true
  formal : List Shape
  inputs : (inputArgs routine).mapM (fun a => shape? a.type) = some formal
  program : Program routine

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    if same : stmt == .routine r then
      let raw ← PostgresScript.checkDeferredBody source r parsed
      if h : polyResultDeducible r = true ∧ SQLDefinition.polyDefaults r = true ∧ SQLDefinition.safeSettings r = true then
        match inputs : (inputArgs r).mapM (fun a => shape? a.type) with
        | some slots => return ⟨r,same,raw,h.1,h.2.1,h.2.2,slots,inputs,← compile r⟩
        | none => none
    none
  | _ => none

private def operation : Guarded.Need → String
  | .none => "none"
  | .add _ => "homogeneous-addition"
  | .offset _ => "integer-offset"
  | .minimum _ => "homogeneous-min-and-order"
  | .ordered _ => "ordering"
  | .equality _ => "equality"
  | .assignment _ => "integer-assignment"

private def Program.details : Program r → String × List String × Json
  | .projection w _ _ => ("projection",[],Json.mkObj [
      ("inputPositions",toJson (w.indices.map (· + 1)))])
  | .scalar _ w =>
    ("scalar",[],Json.mkObj [("operations",toJson w.targets.tokens)])
  | .container w =>
    ("container",["stock-container-operations"],Json.mkObj [
      ("operations",toJson (w.program.map fun p => p.snd.token))])
  | .discard _ w _ =>
    ("discard",[],Json.mkObj [("operations",toJson w.targets.tokens)])
  | .guarded w =>
    let needs := if w.shape.need == .none then [] else [operation w.shape.need]
    ("guarded",needs,Json.mkObj [("operation",toJson w.action.token),
      ("generatorColumns",toJson w.shape.cols),("compatible",toJson w.family)])
  | .maximum w => ("greatest-max",["homogeneous-max-and-order"],Json.mkObj [
      ("arrayPosition",toJson w.seed.slot),("reverse",toJson w.reverse),
      ("index",toJson w.idx),("seed",if w.seed == .leading then "argument-1" else "subscript-1")])
  | .defaultText w => ("text-default",["strict-text-cast"],Json.mkObj [
      ("omitted",toJson w.fallback),("explicitNull",Json.null)])
  | .missing w => ("missing-range",["unchanged-first-use-catalog"],Json.mkObj [
      ("relation",toJson w.name),("sqlstate","42P01")])

def report? (source : String) (stmt : Advanced.Statement) : Option Json := do
  let c ← certify? source stmt
  let r := c.routine
  let (rule,extra,detail) := c.program.details
  let args := inputArgs r
  -- Position counts input slots only. Defaults in the AST use declaration
  -- positions, including OUT-only arguments, so translate them first.
  let sourcePositions := (r.arguments.zipIdx.filter fun (a,_) => a.mode != .output).map Prod.snd
  let slots := (args.zip c.formal).zipIdx.map fun ((arg,s),i) =>
    Json.mkObj [("position",toJson (i+1)),("name",toJson arg.name),("type",toJson (label s)),
      ("declared",toJson (typeNameLabel arg.type.name)),
      ("variadic",toJson (arg.mode == RoutineMode.variadic)),
      ("inout",toJson (arg.mode == RoutineMode.inout)),
      ("default",toJson (r.defaults.any (fun d => sourcePositions[i]? == some d.1)))]
  let common := args.any fun a => (polyType? a.type).any (·.compatible)
  let simple := args.any fun a => (polyType? a.type).any (!·.compatible)
  let linked := args.any fun a => (polyType? a.type).any fun t => t.shape == .range || t.shape == .multirange
  let obligations := ["registered-declaration","resolved-input-types"] ++
    (if simple then ["simple-family-oid"] else []) ++ (if common then ["common-type-coercions"] else []) ++
    (if args.any (fun a => (polyType? a.type).any (·.shape == .nonarray)) then ["non-array-element"] else []) ++
    (if linked then ["linked-range-subtype"] else []) ++
    (if args.any (·.mode == RoutineMode.variadic) then ["packed-variadic"] else []) ++
    (if !r.defaults.isEmpty then ["default-or-supplied"] else []) ++
    (if anonymousSqlRecord r then ["caller-record-descriptor"] else []) ++ extra
  let conditions := [
    "The selected SQL declaration is installed and entered with a legal PostgreSQL 16.15 argument binding, scalar element types, stock array and range identities, compatible collations and the indicated stock operations.",
    "Specialization uses resolved input types in declaration order after defaults, compatible coercions and variadic packing. Execution and the existence of a caller are outside the judgment."]
  let conditions := if rule == "missing-range" then conditions ++
      ["First use retains the fresh catalog and search path. FROM lookup fails before output assignment."] else conditions
  return Json.mkObj [
    ("kind","polymorphic"),("stage","conditional-sql-body"),("rule",toJson rule),
    ("conditions",toJson conditions),("obligations",toJson obligations),("inputs",toJson slots),
    ("setReturning",toJson (r.result matches .setOf _ | .table _)),("callerRecord",toJson (anonymousSqlRecord r)),
    ("routineKind",if r.result == .procedure then "procedure" else "function"),
    ("declaredOutputs",toJson ((outputArgs r).map fun a => a.name)),
    ("resultTypes",if rule == "missing-range" then Json.null else toJson (c.program.results.map label)),
    ("derivation",detail),("specialization",Json.mkObj [
      ("provenance","resolved-declaration-slots"),("callerSupplied",false),
      ("resolver","invocationRoutine"),("inputOrder","declaration"),
      ("scope","For every legal substitution satisfying the residual obligations."),
      ("schema",toJson r.schema),("routine",toJson r.name)])]

end SQLean.RoutineContract.PolymorphicObligation
