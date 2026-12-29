import SQLean.PLpgSQL.Initial
import SQLean.InitialCatalog.Relations
import SQLean.ExplainContract.CommandChecker
import SQLean.MaterializationContract.Json

/-! EXPLAIN ANALYZE in a literal EXECUTE can create a table, even when the
plan rows are discarded. Recheck each utility and its physical destination
against the state produced by the preceding utility. -/
namespace SQLean.PLpgSQL.InlinePopulation
open Advanced MaterializationContract
open Lean (Json toJson)

structure Action where
  source : Name
  target : Name
  /-- none is SELECT INTO. Some b is CREATE TABLE AS [WITH [NO] DATA]. -/
  ctas : Option Bool
  deriving BEq, DecidableEq

def star (name : Name) : Advanced.Query :=
  {body := .select {items := [.all none none],source := some (.table name none [] none)}}

def Action.dest (a : Action) : SelectIntoTarget := ⟨.permanent,{name := a.target}⟩

def Action.into (a : Action) : QueryInto :=
  ⟨a.dest.destination,false,star a.source,a.ctas.getD true,none⟩

def Action.child (a : Action) : ExplainChild :=
  match a.ctas with
  | none => .selectInto a.dest (star a.source)
  | some data => .materialization (.create false false none a.target [] (star a.source) data)

def options : List ExplainOption := [.setting "analyze" .omitted]

def command? (sql : String) : Option Action := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .explainCommand opts child ← (Advanced.parse sql).toOption | none
  let (target,q,ctas) ← match child with
    | .selectInto t q => some (t.relation.name,q,none)
    | .materialization (.create false false none name [] q data) => some (name,q,some data)
    | _ => none
  let .select core := q.body | none
  let some (.table name none [] none) := core.source | none
  let a : Action := ⟨name,target,ctas⟩
  guard (opts == options && child == a.child && DDLContract.exactName name &&
    !InitialCatalog.relationNames.contains name && DDLContract.exactName target && target.utf8ByteSize ≤ 62)
  return a

def parseBody : Nat → PLProgram → Option (List Action)
  | 0, _ => none
  | _+1, .done => some []
  | n+1, .executeSQL (.runtime (.literal (.text sql))) [] .discard rest => do
    return (← command? sql) :: (← parseBody n rest)
  | _, _ => none

structure Open (p : PLProgram) where
  actions : List Action
  nonempty : 0 < actions.length
  parsed : parseBody 65 p = some actions

def certify (p : PLProgram) : Option (Open p) :=
  match h : parseBody 65 p with
  | some (x :: xs) => some ⟨x::xs,Nat.zero_lt_succ _,h⟩
  | _ => none

private def width? (col : StoredColumn) : Option Nat := do
  guard (DDLContract.userColumn col.name && col.collation.isNone && col.type.modifiers.isEmpty)
  match col.type.name with
  | .smallInt => some 16
  | .int => some 32
  | .bigInt => some 64
  | _ => none

def cell (col : StoredColumn) (value : Option String) : Bool := Id.run do
  let some bits := width? col | return false
  let some text := value | return col.nullable
  let some n := text.toInt? | return false
  return toString n == text && -(2 ^ (bits - 1) : Int) ≤ n && n < (2 ^ (bits - 1) : Int)

def ordinary (r : Store) : Bool :=
  r.id.schema == "public" && r.definition.isNone && r.indexes.isEmpty && r.populated &&
    !r.columns.isEmpty && r.columns.all (fun c => (width? c).isSome) &&
    r.rows.all (fun row => (r.columns.zip row).all (fun (c,v) => cell c v))

def supported (x : PreparedMaterialization.Site) (s : State) : Bool :=
  PreparedMaterialization.legal x s && x.defaultMethod == "heap" && x.temporarySchema.isNone &&
    x.permanentSpace == x.databaseSpace && s.superuser && s.creationSchema == some "public" &&
    s.createSchemas.contains "public" && s.searchPath == ["pg_catalog","public"] &&
    s.otherRelations.isEmpty && s.stores.all ordinary &&
    s.stores.all (fun r => s.types.contains (arrayId r.id))

def environment? (schema : String) : Option (PreparedMaterialization.Site × State) := do
  let doc ← (Json.parse schema).toOption
  let some x ← (PreparedMaterialization.decode schema).toOption | none
  let some s ← (MaterializationContract.decode schema).toOption | none
  let wire ← (doc.getObjVal? "materializationState").toOption
  guard (supported x s && doc == Json.mkObj [("tables",.arr #[]),("materializationState",wire),
    ("executeIntoState",toJson x)])
  return (x,s)

def inputs (x : PreparedMaterialization.Site) (s : State) : ExplainContract.Inputs :=
  ⟨.basicV37,catalog s,[],[],some s,some x⟩

abbrev Storage (x : PreparedMaterialization.Site) (s : State) (a : Action) :=
  QueryMaterialization.Certificate .basicV37 (some s) (some x) a.into .analyze

structure Success (x : PreparedMaterialization.Site) (s : State) (a : Action) where
  utility : ExplainContract.CommandCertificate (inputs x s) options a.child
  storage : Storage x s a
  after : State
  effect : storage.after = some after
  agrees : (utility.after.map encode == some (encode after)) = true
  placement : PreparedMaterialization.Placement
  physical : (storage.physical == some placement) = true
  covered : supported x after = true

inductive Failure (x : PreparedMaterialization.Site) (s : State) (a : Action) : String → Prop where
  | missing (closed : a.source ∈ s.closedNames) (absent : visible s a.source = none)
      (unbound : bindDefinition s a.into.query = none) : Failure x s a "42P01"
  | duplicate (source : visible s a.source = some "public")
      (resolved : PreparedMaterialization.destinationTarget s x a.into.destination = .ok dest)
      (present : occupied s dest = true) : Failure x s a "42P07"

private theorem occupiedExcludes {a : Action}
    (present : occupied s addr = true)
    (h : QueryMaterialization.Transition s x a.into addr bound out source .analyze after physical) : False := by
  cases h with
  | skipped _ guarded => exact Bool.false_ne_true guarded
  | created _ vacant => rw [vacant] at present; contradiction

theorem Failure.excludes {x s a code} (bad : Failure x s a code) : ¬ Nonempty (Storage x s a) := by
  rintro ⟨c⟩
  have before := Option.some.inj c.supplied
  have context := Option.some.inj c.provided
  cases bad with
  | missing _ _ absent =>
    rw [before,c.definition] at absent
    contradiction
  | duplicate _ resolved present =>
    have same := (congrArg (fun s => PreparedMaterialization.destinationTarget s x a.into.destination) before).trans
      (congrArg (fun x => PreparedMaterialization.destinationTarget c.before x a.into.destination) context)
    rw [same,c.resolved] at resolved
    rw [before] at present
    cases resolved
    exact occupiedExcludes (a := a) present c.transition

theorem Failure.noSuccess (bad : Failure x s a code) : ¬ Nonempty (Success x s a) := by
  rintro ⟨c⟩
  exact bad.excludes ⟨c.storage⟩

private def success? (x : PreparedMaterialization.Site) (s : State) (a : Action) :
    Option (Success x s a) := do
  let utility ← (ExplainContract.checkCommand (inputs x s) options a.child 1024).toOption
  let storage ← (QueryMaterialization.check .basicV37 (some s) (some x) a.into .analyze).toOption
  match effect : storage.after with
  | none => none
  | some after =>
    let some placement := storage.physical | none
    if agrees : (utility.after.map encode == some (encode after)) = true then
      if physical : (storage.physical == some placement) = true then
        if covered : supported x after = true then
          return ⟨utility,storage,after,effect,agrees,placement,physical,covered⟩
    none

private def failure? (x : PreparedMaterialization.Site) (s : State) (a : Action) :
    Option {code // Failure x s a code} := do
  if closed : a.source ∈ s.closedNames then
    match found : visible s a.source with
    | none =>
      match absent : bindDefinition s a.into.query with
      | none => return ⟨"42P01",.missing closed found absent⟩
      | _ => none
    | some "public" =>
      match target : PreparedMaterialization.destinationTarget s x a.into.destination with
      | .ok id =>
        if occupied : MaterializationContract.occupied s id = true then
          return ⟨"42P07",.duplicate found target occupied⟩
        none
      | _ => none
    | _ => none
  else none

inductive Run (x : PreparedMaterialization.Site) :
    State → List Action → List PreparedMaterialization.Placement → Except String State → Prop where
  | done : Run x s [] [] (.ok s)
  | next (step : Success x s a) (tail : Run x step.after rest placements out) :
      Run x s (a :: rest) (step.placement :: placements) out
  | stop (bad : Failure x s a code) : Run x s (a :: rest) [] (.error code)

structure Result (x : PreparedMaterialization.Site) (s : State) (actions : List Action) where
  completed : List PreparedMaterialization.Placement
  out : Except String State
  proof : Run x s actions completed out

def run? (x : PreparedMaterialization.Site) (s : State) :
    (actions : List Action) → Option (Result x s actions)
  | [] => some ⟨[],.ok s,.done⟩
  | a :: rest => do
    if let some ⟨code,bad⟩ := failure? x s a then return ⟨[],.error code,.stop bad⟩
    let step ← success? x s a
    let tail ← run? x step.after rest
    return ⟨step.placement :: tail.completed,tail.out,.next step tail.proof⟩

structure Execution (p : PLProgram) (schema : String) where
  openBody : Open p
  site : PreparedMaterialization.Site
  state : State
  supplied : environment? schema = some (site,state)
  result : Result site state openBody.actions

def execute? (w : Open p) (schema : String) : Option (Execution p schema) := do
  match supplied : environment? schema with
  | none => none
  | some (x,s) => return ⟨w,x,s,supplied,← run? x s w.actions⟩

def conditions := [
  "The supplied public heap tables, integer rows, relation and type inventory and physical defaults describe this superuser session. The inventory covers source lookup through pg_catalog and public, destination names and implicit array names.",
  "Rows are compared as bags. No concurrent changes, rewrite rules, DDL hooks, inherited tables, row security, read-only context or additional dependencies affect execution."]

def Action.report (a : Action) :=
  Json.mkObj [("source",toJson a.source),("target",toJson a.target),
    ("command",if a.ctas.isSome then "create-table-as" else "select-into"),
    ("withData",toJson (a.ctas.getD true))]

def Open.report (w : Open p) :=
  Json.mkObj [("kind","explained-population"),("stage","inline-execution"),
    ("commands",toJson (w.actions.map Action.report)),("conditions",toJson conditions),
    ("obligations",toJson ["Supply the closed source and destination inventories, materialized rows, and physical site.",
      "Each ANALYZE child must type-check and produce the same storage effect as the checked physical placement."])]

def Execution.fields (e : Execution p schema) : List (String × Json) :=
  let count := e.result.completed.length
  let failed := match e.result.out with | .ok _ => none | .error _ => some (count+1)
  [("explainedPopulation",Json.mkObj [("stage","inline-execution"),("completed",toJson count),
    ("failedAt",toJson failed),("commands",toJson (e.openBody.actions.map Action.report))])] ++
    match e.result.out with
    | .ok after => [("outputMaterializationState",encode after),("outputTablePlacements",toJson e.result.completed)]
    | .error _ => []

def Execution.issue (e : Execution p schema) : Option SelectContract.Diagnostic :=
  match e.result.out with
  | .ok _ => none
  | .error state => some ⟨"postgresql." ++ state,
      "EXPLAIN ANALYZE failed in generated command " ++ toString (e.result.completed.length+1)⟩

end SQLean.PLpgSQL.InlinePopulation
