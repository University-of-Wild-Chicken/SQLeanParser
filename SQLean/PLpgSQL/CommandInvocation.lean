import SQLean.PLpgSQL.DynamicEntry
import SQLean.PLpgSQL.CommandArguments
import SQLean.PLpgSQL.CollationInspection

/-! Bind a complete, schema-qualified SQL call to the command slots of
a registered PL/pgSQL routine. The input is the caller's own typed tree.
Neither a successful CREATE nor a sample command supplies an argument. -/
namespace SQLean.PLpgSQL.CommandInvocation
open Advanced PostgresScript.PLDefinition
open Lean (Json toJson)

/-- Positional text and boolean literals. Only an identity cast may
surround the actual argument. Unknown strings resolve to text at this
unique candidate. Do not assume an arbitrary coercion will succeed. -/
private def value? (arg : RoutineArgument) (expr : Advanced.Expr) : Option Json := do
  guard (arg.mode == .input)
  let literal ← match expr with
    | .cast e t => do guard (arg.type == t); pure e
    | e => pure e
  match arg.type,literal with
  | ⟨.text,[]⟩,.literal (.text text) =>
    guard (text.utf8ByteSize ≤ 4096 && !text.contains (Char.ofNat 0))
    return .str text
  | ⟨.text,[]⟩,.null => return .null
  | ⟨.bool,[]⟩,.literal (.bool b) => return .bool b
  | _,_ => none

def arguments? (r : Routine) (tree : Advanced.Statement) : Option (List Json) := do
  let ns := r.schema.getD "public"
  let args ← match tree with
    | .procedureCall c => do
      guard (r.result == .procedure && c == {schema := some ns, name := r.name, arguments := c.arguments})
      pure c.arguments
    | .query q => do
      let .select s := q.body | none
      let [.expression (.call path args) none] := s.items | none
      guard (r.result != .procedure && path == [ns,r.name] &&
        q == {body := .select {items := s.items}})
      pure args
    | _ => none
  guard (args.length == r.arguments.length)
  (r.arguments.zip args).mapM (fun (a,e) => value? a e)

def request (sql : String) := Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson sql)]

structure Caller (r : Routine) (doc : Json) where
  sql : String
  exactInput : (doc == request sql) = true
  original : PostgresGrammar.Parsed sql
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  tree : Advanced.Statement
  parsed : Advanced.parse sql = .ok tree
  values : List Json
  supplied : arguments? r tree = some values

def caller? (r : Routine) (doc : Json) : Option (Caller r doc) := do
  let sql ← (doc.getObjValAs? String "routineNamedCall").toOption
  if exactInput : doc == request sql then
    let original ← (PostgresGrammar.parse sql).toOption
    if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
      match parsed : Advanced.parse sql with
      | .ok tree =>
        match supplied : arguments? r tree with
        | some vs => return ⟨sql,exactInput,original,raw,tree,parsed,vs,supplied⟩
        | none => none
      | _ => none
  none

variable {source : String} {r : Routine} {doc : Json}

theorem Caller.deterministic (a b : Caller r doc) (h : a.sql = b.sql) : a.values = b.values := by
  have first := a.parsed
  rw [h,b.parsed] at first
  have actual := a.supplied
  rw [← Except.ok.inj first,b.supplied] at actual
  exact (Option.some.inj actual).symm

def vector (vs : List Json) : String :=
  (Json.mkObj [("tables",.arr #[]),("routineInvocationArguments",toJson vs)]).compress

/-- Feed the very same argument vector into the session checker. Its
decoder enforces arity, non-nullness and the required command slots. -/
def environment? (r : Routine) (vs : List Json) : Option String :=
  CommandArguments.commandSource r.arguments (Json.mkObj [
    ("tables",.arr #[]),("plpgsqlInitialCatalog",.bool true),
    ("routineInvocationArguments",toJson vs)]).compress

def immediate (r : Routine) : Bool :=
  r.result == .procedure && match r.body with
  | .plpgsql (.executeSQL (.runtime expr) [] .discard .done) => CommandBinding.parameter r expr
  | _ => false

inductive Resolution (r : Routine) (vs : List Json) where
  | command (env : String) (bound : environment? r vs = some env)
      (frame : DynamicObligation.Frame r) (resolved : frame.Residual env)
  | inspect (env : String) (bound : environment? r vs = some env)
      (proof : CollationInspection.Certificate .basicV37 r env)
  | handled (env : String) (bound : environment? r vs = some env)
      (proof : CollationInspection.Handled .basicV37 r env)
  | procedure (shape : immediate r = true)
      (checked : CommandArguments.Evidence (CommandArguments.bind (vector vs) r)
        (fun x => RoutineContract.Certificate .basicV37 [] x {})
        (fun x => RoutineContract.check .basicV37 [] x 1024 {}))

def resolve? (r : Routine) (vs : List Json) : Option (Resolution r vs) := do
  if h : immediate r = true then
    return .procedure h (← CommandArguments.routine? .basicV37 [] {} r (vector vs) 1024)
  match bound : environment? r vs with
  | some env =>
    if let some frame := DynamicObligation.frame? r then
      let result ← (CommandEntry.check? frame env).orElse fun _ => SessionEntry.check? frame env
      return .command env bound frame result.down
    if let some proof := CollationInspection.check? .basicV37 r env 1024 then
      return .inspect env bound proof
    return .handled env bound (← CollationInspection.handled? .basicV37 r env 1024)
  | none => none

structure Certificate (source : String) (r : Routine) (doc : Json) where
  call : Caller r doc
  site : DynamicEntry.Installation
  state : LanguageRoutineContract.State
  installed : RegisteredPL source r (some state)
  environment : DynamicEntry.environment? installed.definition = some (site,state)
  checked : installed.registration.before.checkFunctionBodies = true
  schema : installed.registration.certificate.row.schema = r.schema.getD "public"
  resolution : Resolution r call.values

variable {vs : List Json}

def Resolution.Ready : Resolution r vs → Prop
  | .command env _ f _ => environment? r vs = some env ∧ Nonempty (f.Target env)
  | .inspect env _ _ => environment? r vs = some env ∧ Nonempty (CollationInspection.Certificate .basicV37 r env)
  | .handled env _ _ => environment? r vs = some env ∧ Nonempty (CollationInspection.Handled .basicV37 r env)
  | .procedure _ c => CommandArguments.bind (vector vs) r = some c.bound ∧
      CommandArguments.Result (RoutineContract.Certificate .basicV37 [] c.bound {})
        (RoutineContract.check .basicV37 [] c.bound 1024 {}) c.diagnostic

/-- The dynamic command target and compiled body share a declaration,
including its parameter list, and a single parsed call supplies all slots. -/
theorem Certificate.target (c : Certificate source r doc) :
    Nonempty (StoredPLDefinition source r c.installed.definition (some c.state)
      c.installed.registration.certificate.row.source) ∧
    arguments? r c.call.tree = some c.call.values ∧ c.resolution.Ready := by
  refine ⟨c.installed.compiled c.checked,c.call.supplied,?_⟩
  cases c.resolution with
  | command _ h frame ok => exact ⟨h,frame.instantiate ok⟩
  | inspect _ h proof => exact ⟨h,⟨proof⟩⟩
  | handled _ h proof => exact ⟨h,⟨proof⟩⟩
  | procedure _ result => exact ⟨result.resolved,result.checked⟩

def check? (source : String) (doc : Json) : Option ((r : Routine) × Certificate source r doc) := do
  match parsed : Advanced.parse source, header : Advanced.quotedRoutineHeader? source with
  | .ok (.routine r),some d =>
    let call ← caller? r doc
    match env : DynamicEntry.environment? d with
    | some (site,state) =>
      let installed ← (registerPL source r (some state) [] 1024 parsed).toOption
      if h : installed.registration.before.checkFunctionBodies = true ∧
          installed.registration.certificate.row.schema = r.schema.getD "public" then
        have eq := Option.some.inj (installed.header.symm.trans header)
        return ⟨r,call,site,state,installed,by rw [eq]; exact env,h.1,h.2,← resolve? r call.values⟩
      none
    | none => none
  | _,_ => none

def Certificate.issue (c : Certificate source r doc) : Option SelectContract.Diagnostic :=
  match c.resolution with
  | .procedure _ result => result.diagnostic
  | _ => none

def Certificate.conditions (c : Certificate source r doc) : List String :=
  [match c.site with
   | .temporary => "Install the declaration in the session's new pg_temp namespace."
   | .publicSchema => "Install the declaration in an empty public schema."
   | .suppliedSchema => "Supply the displayed empty writable schema before installing this declaration.",
   "Use the exact qualified caller with this single installed candidate, a fresh PostgreSQL 16.15 session, stock types, functions and defaults, temporary object privileges and no prepared statements.",
   "The judgment covers command binding and static analysis. Planning, data, execution effects and runtime exceptions are external."] ++
  match c.resolution with
  | .inspect .. => CollationInspection.conditions
  | .handled .. => CollationInspection.caughtConditions
  | _ => []

def Certificate.json (c : Certificate source r doc) : Json :=
  let (rule,extra) : String × List (String × Json) := match c.resolution with
    | .command _ _ frame _ => (frame.rule,[])
    | .procedure .. => ("procedure-discard",[])
    | .inspect _ _ proof => ("collation-inspection",[
        ("viewColumns",toJson (proof.fields.map (·.name)))])
    | .handled _ _ proof =>
      let (prep,view) := proof.phase.codes
      ("collation-inspection",[("caughtCommand",Json.mkObj [("prepare",toJson prep),("view",toJson view)])])
  Json.mkObj ([("rule",toJson rule),("installation",toJson c.site.label),
    ("schema",toJson c.installed.registration.certificate.row.schema),("routine",toJson r.name),
    ("kind",toJson (if r.result == .procedure then "procedure" else "function")),
    ("caller",toJson c.call.sql),("arguments",toJson c.call.values)] ++ extra)

end SQLean.PLpgSQL.CommandInvocation
