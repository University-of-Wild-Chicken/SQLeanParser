import SQLean.RoutineContract.TableCalls

/-! Ordinary aggregates implemented by installed SQL functions. At creation
time the state can still have a pseudo-OID. A later aggregate expression
supplies the missing element type before either support body is checked. -/
namespace SQLean.RoutineContract.PolymorphicAggregateCalls
open Advanced SelectContract
open Lean (Json toJson)

inductive Ty where
  | int | ints | element | array
  deriving Repr, BEq, DecidableEq

def Ty.label : Ty → String
  | .int => "integer" | .ints => "integer[]" | .element => "anyelement" | .array => "anyarray"

def Ty.poly (t : Ty) := t == .element || t == .array
def Ty.collection (t : Ty) := t == .ints || t == .array

/-- Substitute one element identity for *all* occurrences of this family.
The abstract case is needed when matching a polymorphic aggregate to its
support functions, even if all observed calls later supply integers. -/
def Ty.subst (fixed : Bool) : Ty → Ty
  | .element => if fixed then .int else .element
  | .array => if fixed then .ints else .array
  | t => t

def Ty.concrete (t : Ty) : ScalarType := if t.collection then .array .int32 else .int32

def builtin? (t : DataType) : Option Ty := do
  guard t.modifiers.isEmpty
  match polyType? t with
  | some ⟨false,.element⟩ => return .element
  | some ⟨false,.array⟩ => return .array
  | _ =>
    match routineType t with
    | some .int32 => return .int
    | some (.array .int32) => return .ints
    | _ =>
      let .named none "int4" := t.name | none
      return .int

def written? : RoutineTargetType → Option Ty
  | .named t => do
    guard (!t.setOf && !t.arrayKeyword)
    let b ← builtin? t.base
    match t.bounds with
    | [] => return b
    | [none] => guard (b == .int); return .ints
    | _ => none
  | _ => none

def attr? : DefinitionValue → Option Ty
  | .name ["anyelement"] => some .element
  | .name ["anyarray"] => some .array
  | .name ["int4"] | .keyword "int" | .keyword "integer" => some .int
  | .typed t => written? t
  | _ => none

def fresh (n : Name) := exactIdentifier n && !InitialCatalog.catalogNames.contains n &&
    !InitialCatalog.routineNames.contains n

structure Support where
  routine : Routine
  parameters : List Ty

/-- The first argument and return type must coincide. Consequently both
the transition and the optional unary final preserve the state type. -/
def support? (r : Routine) : Option Support := do
  guard (r.schema == some "public" && fresh r.name && r.defaults.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty && r.arguments.all (·.mode == .input) &&
    (r.body matches .quoted _ | .quotedCommands _) && SQLDefinition.safeSettings r &&
    (functionBehavior r).isOk && signatureNamesValid r)
  let .scalar t := r.result | none
  let args ← r.arguments.mapM fun a => builtin? a.type
  guard (args.head? == some (← builtin? t) && args.tail.all (fun x => !x.collection))
  return ⟨r,args⟩

def registry? (doc : Json) : Option (List Support) := do
  let .ok (some reg) := CallContract.decodeRegistry doc.compress | none
  guard (reg.searchPath == ["public"] && reg.dropConditions.isNone &&
    (reg.definitions.map (·.name)).Nodup)
  reg.definitions.mapM support?

def lookup? (fs : List Support) (v : DefinitionValue) : Option Support := do
  let .name path := v | none
  let n ← path.getLast?
  guard (path == [n] || path == ["public",n])
  fs.find? (·.routine.name == n)

structure Plan where
  name : Name
  args : List Ty
  state : Ty
  init : String
  transition : Support
  final : Option Support

def plan? (fs : List Support) (cmd : CallableDefinition) : Option Plan := do
  let .aggregate false path decl opts := cmd | none
  let n ← path.getLast?
  guard (fresh n && (path == [n] || path == ["public",n]) && !fs.any (·.routine.name == n) &&
    (opts.map (·.name)).Nodup && opts.all (fun o => o.value.isSome &&
       ["sfunc","stype","finalfunc","basetype","initcond"].contains o.name))
  let get := fun k => (opts.find? (·.name == k)).bind (·.value)
  let args ← match decl with
    | .legacy => do pure [← attr? (← get "basetype")]
    | .arguments direct none => do
      guard ((get "basetype").isNone && direct.all fun a =>
        a.name.isNone && (a.mode == .unspecified || a.mode == .input))
      direct.mapM (fun a => written? a.type)
    | _ => none
  let state ← attr? (← get "stype")
  let .string init ← get "initcond" | none
  let trans ← lookup? fs (← get "sfunc")
  let last ← (get "finalfunc").mapM (lookup? fs)
  guard (args.length < 100 && args.all (fun t => !t.collection) &&
    init == (if state.collection then "{}" else "0") &&
    (trans :: last.toList).all fun f => f.parameters.head?.any (·.collection == state.collection))
  return ⟨n,args,state,init,trans,last⟩

def Support.Fits (f : Support) (actual : List Ty) : Prop :=
  ∃ fixed : Bool, f.parameters.map (Ty.subst fixed) = actual

instance (f : Support) (actual : List Ty) : Decidable (f.Fits actual) := by
  unfold Support.Fits
  infer_instance

def Plan.determined (p : Plan) : Bool := !p.state.poly || p.args.any Ty.poly
def Plan.Trans (p : Plan) := p.transition.Fits (p.state :: p.args)
def Plan.Final (p : Plan) : Prop := match p.final with
  | none => True
  | some f => f.Fits [p.state]

structure Valid (p : Plan) : Prop where
  determined : p.determined = true
  transition : p.Trans
  final : p.Final

inductive Decision (p : Plan) where
  | ambiguous (bad : p.determined = false)
  | noTransition (ready : p.determined = true) (bad : ¬p.Trans)
  | noFinal (ready : p.determined = true) (step : p.Trans) (bad : ¬p.Final)
  | created (proof : Valid p)

def decidePlan (p : Plan) : Decision p :=
  if d : p.determined then
    if step : p.transition.Fits (p.state :: p.args) then
      letI : Decidable p.Final := by unfold Plan.Final; cases p.final <;> infer_instance
      if last : p.Final then .created ⟨d,step,last⟩ else .noFinal d step last
    else .noTransition d step
  else .ambiguous (Bool.eq_false_iff.mpr d)

def Decision.issue {p : Plan} : Decision p → Option (String × String)
  | .ambiguous _ => some ("state","42P13")
  | .noTransition .. => some ("transition","42883")
  | .noFinal .. => some ("final","42883")
  | .created _ => none

theorem Decision.characterization {p : Plan} (d : Decision p) :
    d.issue = none ↔ Valid p := by
  cases d with
  | ambiguous bad => simp [issue]; exact fun v => by rw [v.determined] at bad; contradiction
  | noTransition _ bad => simp [issue]; exact fun v => bad v.transition
  | noFinal _ _ bad => simp [issue]; exact fun v => bad v.final
  | created h => exact iff_of_true rfl h

def Plan.report (p : Plan) (phase : String) := Json.mkObj [
  ("phase",toJson phase),("aggregate",toJson p.name),("arguments",toJson (p.args.map Ty.label)),
  ("state",toJson p.state.label),("initial",toJson p.init),("transition",toJson p.transition.routine.name),
  ("final",toJson (p.final.map (·.routine.name)))]

structure Definition (doc : Json) (cmd : CallableDefinition) where
  functions : List Support
  decoded : registry? doc = some functions
  plan : Plan
  extracted : plan? functions cmd = some plan
  decision : Decision plan

def definition? (doc : Json) (cmd : CallableDefinition) : Option (Definition doc cmd) := do
  match decoded : registry? doc with
  | some fs =>
    match found : plan? fs cmd with
    | some p => return ⟨fs,decoded,p,found,decidePlan p⟩
    | _ => none
  | _ => none

def create? (doc : Json) (cmd : CallableDefinition) : Option (Definition doc cmd) := do
  let installed ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",Json.arr #[]),("routineRegistry",installed)])
  definition? doc cmd

variable {p : Plan} {doc : Json} {q : Advanced.Query} {tables : Catalog} {pr : Profile}

/-- No second overload resolution takes place at execution. Creation-time
matches still name the same support signatures after specialization. -/
theorem Support.Fits.concrete {f : Support} {xs : List Ty} (h : f.Fits xs) :
    f.parameters.map Ty.concrete = xs.map Ty.concrete := by
  obtain ⟨fixed,rfl⟩ := h
  rw [List.map_map]
  congr 1
  funext t
  cases t <;> cases fixed <;> rfl

def caller (r : Routine) (ts : List ScalarType) : PLpgSQL.Caller :=
  if hasPolySignature r then TableCalls.caller ts else {}

/-- Each support function receives precisely the actual vector implied by
the state and the caller. The ordinary SQL checker checks its whole body. -/
structure Body (pr : Profile) (tables : Catalog) (f : Support) (ts : List ScalarType) : Prop where
  arguments : f.parameters.map Ty.concrete = ts
  checked : Certificate pr tables f.routine (caller f.routine ts)

def body? (pr : Profile) (tables : Catalog) (f : Support) (ts : List ScalarType)
    (args : f.parameters.map Ty.concrete = ts) : Option (PLift (Body pr tables f ts)) := do
  let proof ← (RoutineContract.check pr tables f.routine 1024 (caller f.routine ts)).toOption
  return ⟨⟨args,proof.down⟩⟩

def Plan.Finish (p : Plan) (pr : Profile) (tables : Catalog) : Prop :=
  match p.final with
  | none => True
  | some f => Body pr tables f [p.state.concrete]

def finish? (pr : Profile) (tables : Catalog) (p : Plan) (valid : Valid p) :
    Option (PLift (p.Finish pr tables)) := do
  match last : p.final with
  | none => return ⟨by simp [Plan.Finish,last]⟩
  | some f =>
    have fit : f.Fits [p.state] := by simpa only [Plan.Final,last] using valid.final
    let ok ← body? pr tables f [p.state.concrete] fit.concrete
    return ⟨by simpa only [Plan.Finish,last] using ok.down⟩

private def operand : Advanced.Expr → Bool
  | .column q n s => exactIdentifier n && q.all exactIdentifier && s.all exactIdentifier
  | .literal (.int v) => v ≤ 2147483647
  | .binary .add l r => operand l && operand r
  | _ => false

/-- The grouped shape projects and orders by the identical grouping
column. This avoids inferring functional dependencies or resolving
conflicting SELECT aliases. -/
def projection? (p : Plan) (q : Advanced.Query) : Option TableCalls.Plan := do
  let .select s := q.body | none
  let some src@(.table rel alias [] schema) := s.source | none
  guard (rel != p.name && schema.getD "public" == "public" &&
      exactIdentifier rel && alias.all exactIdentifier &&
      q == {body := .select {source := s.source,items := s.items,groupBy := s.groupBy},orderBy := q.orderBy})
  let (before,term) ← match s.items with
    | [.expression e none] => do
      guard (s.groupBy.isEmpty && q.orderBy.isEmpty)
      pure ([],e)
    | [head@(.expression key@(.column none n none) none),.expression e none] => do
      guard (exactIdentifier n && n != p.name && s.groupBy == [key] && q.orderBy == [{expr := key}])
      pure ([head],e)
    | _ => none
  let (path,args) ← match term with
    | .pgScalar (.quantifiedCall .star path [] []) [] => some (path,[])
    | .call path (e :: es) => some (path,e :: es)
    | _ => none
  guard ((path == [p.name] || path == ["public",p.name]) && args.length == p.args.length &&
    args.all operand && !(args.isEmpty && before.isEmpty))
  return ⟨before,[],args,p.name,rel,src,[]⟩

def Plan.column (p : Plan) : OutputColumn := {name := p.name,type := ⟨p.state.concrete,true⟩}

structure Use (pr : Profile) (tables : Catalog) (p : Plan) (q : Advanced.Query) where
  valid : Valid p
  projection : TableCalls.Plan
  projected : projection? p q = some projection
  row : TableCalls.Row pr tables projection
  actual : row.types = p.args.map Ty.concrete
  groupKey : (row.cols.drop projection.args.length).all (fun c => c.type.base == .text) = true
  transition : Body pr tables p.transition (p.state.concrete :: row.types)
  final : p.Finish pr tables

def use? (pr : Profile) (tables : Catalog) (p : Plan) (q : Advanced.Query) (valid : Valid p) :
    Option (Use pr tables p q) := do
  guard (!tables.isEmpty && !tables.any (·.name == p.name))
  match projected : projection? p q with
  | some plan =>
    let row ← TableCalls.row? pr tables plan
    if actual : row.types = p.args.map Ty.concrete then
      if group : (row.cols.drop plan.args.length).all (fun c => c.type.base == .text) then
        let first ← body? pr tables p.transition (p.state.concrete :: row.types) (by
          rw [actual]; exact valid.transition.concrete)
        let last ← finish? pr tables p valid
        return ⟨valid,plan,projected,row,actual,group,first.down,last.down⟩
    none
  | none => none

def Use.columns (c : Use pr tables p q) := c.row.output p.column

theorem Use.output_at (c : Use pr tables p q) :
    c.columns[c.projection.before.length]? = some p.column := c.row.position p.column

structure Invocation (pr : Profile) (tables : Catalog) (doc : Json) (q : Advanced.Query) where
  sql : String
  supplied : doc.getObjValAs? String "aggregateDefinition" = .ok sql
  raw : PostgresGrammar.Parsed sql
  reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none
  command : CallableDefinition
  parsed : Advanced.parse sql = .ok (.callableDefinition command)
  definition : Definition doc command
  checked : Use pr tables definition.plan q

def invoke? (pr : Profile) (tables : Catalog) (doc : Json) (q : Advanced.Query) :
    Option (Invocation pr tables doc q) := do
  match supplied : doc.getObjValAs? String "aggregateDefinition" with
  | .ok sql =>
    let raw ← (PostgresGrammar.parse sql).toOption
    if reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none then
      match parsed : Advanced.parse sql with
      | .ok (.callableDefinition cmd) =>
        let d ← definition? doc cmd
        let .created valid := d.decision | none
        return ⟨sql,supplied,raw,reductions,cmd,parsed,d,← use? pr tables d.plan q valid⟩
      | _ => none
    none
  | _ => none

def direct? (pr : Profile) (tables : Catalog) (doc : Json) (q : Advanced.Query) :
    Option (Invocation pr tables doc q) := do
  let fields ← doc.getObj?.toOption
  guard (fields.toList.all fun x => ["tables","routineRegistry","aggregateDefinition"].contains x.1)
  invoke? pr tables doc q

def Support.matchesDefinition (f : Support) (r : Routine) :=
  f.routine == {r with schema := some "public"}

def Plan.uses (p : Plan) (r : Routine) :=
  p.transition.matchesDefinition r || p.final.any (·.matchesDefinition r)

structure Context (pr : Profile) (tables : Catalog) (r : Routine) (doc : Json) (source : String) where
  raw : PostgresGrammar.Parsed source
  reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none
  query : Advanced.Query
  parsed : Advanced.parse source = .ok (.query query)
  invocation : Invocation pr tables doc query
  selected : invocation.definition.plan.uses r = true

def context? (pr : Profile) (tables : Catalog) (r : Routine) (doc : Json) (source : String) :
    Option (Context pr tables r doc source) := do
  let fields ← doc.getObj?.toOption
  guard (r.schema.getD "public" == "public" &&
    fields.get? "routineNamedCall" == some (.str source) &&
    fields.toList.all fun x => ["tables","routineRegistry","aggregateDefinition","routineNamedCall"].contains x.1)
  let raw ← (PostgresGrammar.parse source).toOption
  if reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.query q) =>
      let c ← invoke? pr tables doc q
      if used : c.definition.plan.uses r then return ⟨raw,reductions,q,parsed,c,used⟩
      none
    | _ => none
  none

def Invocation.report (c : Invocation pr tables doc q) : Json :=
  let plan := c.definition.plan
  let concrete := fun t : Ty => (t.subst true).label
  let state := concrete plan.state
  let step := state :: plan.args.map concrete
  let last := plan.final.map (fun _ => [state])
  (plan.report "invocation").setObjVal! "bodies" (Json.mkObj [
    ("transition",toJson step),("final",toJson last),("result",toJson state)])

def conditions := [
  "The public registry lists installed SQL functions without overloads or missing competitors. The stock pg_catalog precedes public. No conflicting types, operators, casts, privilege restrictions or hooks.",
  "The declaration targets a fresh public aggregate. For calls the supplied aggregate definition is already installed, and supplied tables project all visible input columns.",
  "Creation checks signatures only. Calls check both selected SQL bodies with the inferred argument types. Data values, ordering within groups, execution effects and other type specializations remain external."]

end SQLean.RoutineContract.PolymorphicAggregateCalls
