import SQLean.PLpgSQL.InlinePopulation
import SQLean.SuppliedTableAs
import SQLean.DDLContract.SchemaCreate

/-! Literal EXPLAIN ANALYZE commands in a DO block can install public
tables. Thread the visible descriptors, relation names and row types
through the commands in execution order. A failure carries its ordinal
but no successor catalog. Physical placement and row bags require the
separate InlinePopulation execution judgment. -/
namespace SQLean.SuppliedInlinePopulation
open Advanced SelectContract PLpgSQL.InlinePopulation
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-inline-population-v0.1"
def conditions := SuppliedTableAs.conditions ++ [
  "The stock PL/pgSQL handler executes these literal commands in order in one writable transaction. Read privileges, ordinary heap sources, no row security, inheritance or rewrite rules, and successful plan execution are assumed.",
  "Each successful command makes its table descriptor available to the next. Failure rolls back the block. WITH NO DATA still requires a valid query. Row values and physical placement are outside this judgment."]

structure State where
  tables : Catalog
  names : TableNamespace.State

def initial? (schema : String) : Option State := do
  guard (SuppliedAbsentCall.definitionInput schema)
  let s ← SuppliedTableAs.snapshot? schema
  guard (!s.tables.isEmpty)
  return ⟨s.catalog,s.names⟩

structure Ready (s : State) : Prop where
  legal : ViewDefinitionContract.legal s.names {} s.tables = true
  catalog : EnvironmentEvidence .basicV37 s.tables []
  creation : s.names.creationSchema = "public"

private def ready? (s : State) : Option (PLift (Ready s)) := do
  if ok : ViewDefinitionContract.legal s.names {} s.tables = true ∧ s.names.creationSchema = "public" then
    let env ← (checkEnvironment .basicV37 s.tables []).toOption
    return ⟨ok.1,env.down,ok.2⟩
  none

private def ordinary (a : Action) :=
  !InitialCatalog.catalogNames.contains a.source && !InitialCatalog.catalogNames.contains a.target &&
  !InitialCatalog.catalogNames.contains ("_" ++ a.target) && !InitialCatalog.relationNames.contains a.target

/-- For either spelling the underlying SELECT is a single unqualified
star. An index can obstruct a destination but cannot supply that star. -/
inductive Step (s : State) (a : Action) : Except String State → Prop where
  | missing (absent : ("public",a.source) ∉ s.names.relations) :
      Step s a (.error "42P01")
  | duplicate (source : Descriptor.Valid .basicV37 s.tables [] (star a.source) out)
      (occupied : ("public",a.target) ∈ s.names.relations)
      (attempt : SelectIntoContract.create s.tables s.names {} a.dest out = .error (.sql "42P07")) :
      Step s a (.error "42P07")
  | created (source : Descriptor.Valid .basicV37 s.tables [] (star a.source) out)
      (stored : MaterializationContract.storedColumnsOk [] out = true)
      (exact : MaterializationContract.exactStorage out = true)
      (creation : SelectIntoContract.create s.tables s.names {} a.dest out = .ok next)
      (usable : Ready ⟨next.tables,next.after⟩) :
      Step s a (.ok ⟨next.tables,next.after⟩)

private def step? (s : State) (a : Action) : Option {result // Step s a result} := do
  if absent : ("public",a.source) ∉ s.names.relations then return ⟨_,.missing absent⟩
  let q ← (Descriptor.check .basicV37 s.tables [] (star a.source) 1024).toOption
  match creation : SelectIntoContract.create s.tables s.names {} a.dest q.output with
  | .error (.sql "42P07") =>
    if occupied : ("public",a.target) ∈ s.names.relations then
      return ⟨_,.duplicate q.valid occupied creation⟩
    none
  | .ok next =>
    if ok : MaterializationContract.storedColumnsOk [] q.output = true ∧
        MaterializationContract.exactStorage q.output = true then
      let post ← ready? ⟨next.tables,next.after⟩
      return ⟨_,.created q.valid ok.1 ok.2 creation post.down⟩
    none
  | _ => none

inductive Run : State → List Action → Nat → Except String State → Prop where
  | done : Run s [] 0 (.ok s)
  | next (step : Step s a (.ok next)) (tail : Run next rest count result) :
      Run s (a :: rest) (count+1) result
  | stop (step : Step s a (.error code)) : Run s (a :: rest) 0 (.error code)

def CountValid (actions : List Action) (count : Nat) : Except String State → Prop
  | .ok _ => count = actions.length
  | .error _ => count < actions.length

theorem Run.completed (proof : Run s actions count result) : CountValid actions count result := by
  induction proof with
  | done => rfl
  | stop => exact Nat.zero_lt_succ _
  | @next _ _ _ _ _ result _ _ ih => cases result <;> simp_all [CountValid]

structure Result (s : State) (actions : List Action) where
  completed : Nat
  out : Except String State
  proof : Run s actions completed out

private def run? (s : State) : (actions : List Action) → Option (Result s actions)
  | [] => some ⟨0,.ok s,.done⟩
  | a :: rest => do
    match ← step? s a with
    | ⟨.error code,bad⟩ => return ⟨0,.error code,.stop bad⟩
    | ⟨.ok next,step⟩ =>
      let tail ← run? next rest
      return ⟨tail.completed+1,tail.out,.next step tail.proof⟩

structure Certificate (schema : String) (body : PLProgram) where
  parsed : Open body
  stock : parsed.actions.all ordinary = true
  before : State
  supplied : initial? schema = some before
  ready : Ready before
  result : Result before parsed.actions

def check? (schema : String) (body : PLProgram) : Option (Certificate schema body) := do
  let some ⟨before,h⟩ := (initial? schema).attach | none
  let ready ← ready? before
  let parsed ← certify body
  if ok : parsed.actions.all ordinary = true then
    return ⟨parsed,ok,before,h,ready.down,← run? before parsed.actions⟩
  none

variable {schema : String} {body : PLProgram}

def Certificate.issue (c : Certificate schema body) : Option SelectContract.Diagnostic :=
  match c.result.out with
  | .ok _ => none
  | .error code => some ⟨"postgresql." ++ code,
      "EXPLAIN ANALYZE failed in generated command " ++ toString (c.result.completed+1)⟩

def Certificate.tables? (c : Certificate schema body) : Option Catalog :=
  c.result.out.toOption.map (·.tables)

def Certificate.fields (c : Certificate schema body) : List (String × Json) :=
  let n := c.result.completed
  let failed := match c.result.out with | .ok _ => none | .error _ => some (n+1)
  [("explainedPopulation",Json.mkObj [("stage","inline-execution"),("completed",toJson n),
    ("failedAt",toJson failed),("commands",toJson (c.parsed.actions.map Action.report))])] ++
    match c.result.out with
    | .ok after => [("outputTableNamespace",toJson after.names)]
    | .error _ => []

theorem Certificate.rollback (c : Certificate schema body) (failed : c.result.out = .error code) :
    c.tables? = none ∧ c.result.completed < c.parsed.actions.length := by
  have bound := c.result.proof.completed
  rw [failed] at bound
  exact ⟨by rw [tables?,failed]; rfl,bound⟩

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  body : PLProgram
  parsed : Advanced.parse source = .ok (.doBlock body)
  proof : Certificate schema body

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.doBlock body) => return ⟨grammar,actions,body,parsed,← check? schema body⟩
    | _ => none
  else none

end SQLean.SuppliedInlinePopulation
