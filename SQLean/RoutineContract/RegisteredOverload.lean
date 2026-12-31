import SQLean.RoutineContract.RegisteredValues
import SQLean.RoutineContract.StockCall
import SQLean.SetReturningContract.Checker

/-! An unqualified target may have both an installed SQL declaration
and a stock candidate. Qualification here builds a trial for the public
candidate only. An independent selection is required before using it. -/
namespace SQLean.RoutineContract.RegisteredOverload
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

variable {r : Routine} {sql query : String} {reg : Json}

private def single? (q : Advanced.Query) : Option (Name × Name) := do
  let .select s := q.body | none
  let [.expression e alias] := s.items | none
  guard (q == {body := .select {items := s.items,source := s.source}} &&
    (s.source.isNone || (ValuesArguments.table? (.query q)).isSome) && alias.all exactIdentifier)
  let name ← match e with
    | .call [n] _ | .namedCall [n] _ | .pgScalar (.quantifiedCall .variadic [n] _ []) _ => some n
    | _ => none
  guard (name == "concat" || name == "unnest")
  return (name,alias.getD name)

structure Site (reg : Json) (query : String) where
  original : PostgresGrammar.Parsed query
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  tree : Advanced.Query
  parsed : Advanced.parse query = .ok (.query tree)
  name : Name
  label : Name
  target : single? tree = some (name,label)
  trial : Advanced.Statement
  qualified : SearchPath.qualify? name (.query tree) = some trial
  installed : RegisteredTargets.Installed (RegisteredTargets.caller reg (renderPostgres trial))
    (renderPostgres trial)
  registry : SearchPath.Registration installed.routine (RegisteredTargets.caller reg (renderPostgres trial))
  requested : Request installed.routine (renderPostgres trial)
  same : (requested.tree == trial) = true
  called : requested.cmd.name = name
  matched : installed.routine.name = name

/-- A VALUES source must establish identical input types and a common
binding decision at every row, including rows that do not enter STRICT. -/
inductive Inputs (q : Request r sql) where
  | direct (c : Call r sql) (actual : q.uniform? = some (.ok c))
  | rows (b : MixedValues.Batch q) (actual : MixedValues.check? q = some b)

def Inputs.call {q : Request r sql} : Inputs q → Call r sql
  | .direct c _ => c
  | .rows b _ => b.selected.call

private def inputs? (q : Request r sql) : Option (Inputs q) := do
  if (ValuesArguments.table? q.tree).isSome then
    let ⟨batch,checked⟩ ← (MixedValues.check? q).attach
    return .rows batch checked
  match actual : q.uniform? with
  | some (.ok c) => return .direct c actual
  | _ => none

variable {s : Site reg query}

structure Trial (s : Site reg query) where
  inputs : Inputs s.requested
  decision : Decision inputs.call
  evaluated : decide? inputs.call = some decision

private abbrev noCandidate {call : Call r sql} (d : Decision call) :=
  d.issue.map (·.code) = some "postgresql.42883"

private abbrev closedConcat (r : Routine) :=
  StockCall.stock? r = some [⟨"pg_catalog","concat",[2276]⟩] ∧
  PositionalArguments.variadicFamily? r = some false ∧
  ((inputArgs r).dropLast.mapM fun a => routineType a.type) = some [.text]

/-- The only stock named input here is tsvector for unnest(tsvector).
The generated OID inventory and live pg_proc input names are checked
together by the replay. -/
private def stockNames? (r : Routine) : Option (List Name) := do
  match ← StockCall.stock? r with
  | [⟨"pg_catalog","concat",[2276]⟩] => return []
  | [⟨"pg_catalog","unnest",[2277]⟩,⟨"pg_catalog","unnest",[3614]⟩,
     ⟨"pg_catalog","unnest",[4537]⟩] => return ["tsvector"]
  | _ => none

private def missingName (c : Call r sql) : Bool := Id.run do
  let some names := stockNames? r | return false
  let [(0,key,_)] := c.cmd.namedArguments | return false
  return c.values.length == 1 && !names.contains key && (inputArgs r).all (·.name != some key)

variable {t : Trial s}

/-- Unlike VARIADIC anyarray, pg_catalog.concat(VARIADIC "any")
accepts a heterogeneous tail. The explicit VARIADIC form instead
compares the written arity against the unary stock signature. -/
inductive Choice (t : Trial s) where
  | missing (named : missingName t.inputs.call = true) (failed : noCandidate t.decision)
  | arity (known : closedConcat s.installed.routine) (explicit : t.inputs.call.cmd.variadic = true)
      (multiple : 2 ≤ t.inputs.call.values.length) (failed : noCandidate t.decision)
  | stock (known : closedConcat s.installed.routine) (expanded : t.inputs.call.cmd.variadic = false)
      (positional : t.inputs.call.cmd.namedArguments = [])
      (first : t.inputs.call.values.head?.bind (·.type) = some .text)
      (withinLimit : t.inputs.call.values.length ≤ 100) (failed : noCandidate t.decision)
  | installed (preferred : StockCall.Selection t.inputs.call .overload)
      (applicable : ¬ noCandidate t.decision)

private def choose? (t : Trial s) : Option (Choice t) := do
  let c := t.inputs.call
  if failed : noCandidate t.decision then
    if absent : missingName c then return .missing absent failed
    if known : closedConcat s.installed.routine then
      if explicit : c.cmd.variadic = true ∧ 2 ≤ c.values.length then
        return .arity known explicit.1 explicit.2 failed
      if expanded : c.cmd.variadic = false ∧ c.cmd.namedArguments = [] ∧
          c.values.head?.bind (·.type) = some .text ∧ c.values.length ≤ 100 then
        return .stock known expanded.1 expanded.2.1 expanded.2.2.1 expanded.2.2.2 failed
    none
  else
    guard (c.values.length ≤ 100)
    return .installed (← StockCall.select? c .overload) failed

structure Result (t : Trial s) where
  types : List ScalarType
  flags : List Bool
  bound : t.decision.inputs = some (types,flags)
  specialized : Routine
  resolved : invocationRoutine s.installed.routine (some types)
    (arrayPolymorphic s.installed.routine) = .ok specialized
  column : OutputColumn
  projected : DeclaredRange.result? specialized = some [column]
  scalar : s.installed.routine.result matches .scalar _
  body : Certificate .basicV37 [] s.installed.routine (StockCall.caller types)

private def result? (t : Trial s) : Option (Result t) := do
  let ⟨(ts,bs),bound⟩ ← t.decision.inputs.attach
  let r := s.installed.routine
  match resolved : invocationRoutine r (some ts) (arrayPolymorphic r) with
  | .ok inst =>
    match projected : DeclaredRange.result? inst with
    | some [col] =>
      if scalar : r.result matches .scalar _ then
        let body ← (RoutineContract.check .basicV37 [] r 1024 (StockCall.caller ts)).toOption
        return ⟨ts,bs,bound,inst,resolved,col,projected,scalar,body.down⟩
      none
    | _ => none
  | _ => none

def Choice.builtin : Choice t → Bool
  | .stock .. => true
  | _ => false

inductive Outcome (t : Trial s) where
  | refused (d : Diagnostic) (issue : t.decision.issue = some d) (choice : Choice t)
      (notStock : choice.builtin = false)
  | builtin (choice : Choice t) (picked : choice.builtin = true)
  | user (preferred : StockCall.Selection t.inputs.call .overload) (valid : Result t)

private def outcome? (t : Trial s) : Option (Outcome t) := do
  let picked ← choose? t
  match picked with
  | .stock a b c e f g => return .builtin (.stock a b c e f g) rfl
  | .missing a b =>
    let ⟨issue,failed⟩ ← t.decision.issue.attach
    return .refused issue failed (.missing a b) rfl
  | .arity a b c e =>
    let ⟨issue,failed⟩ ← t.decision.issue.attach
    return .refused issue failed (.arity a b c e) rfl
  | .installed prefer h =>
    if let some ⟨issue,failed⟩ := t.decision.issue.attach then
      return .refused issue failed (.installed prefer h) rfl
    return .user prefer (← result? t)

def Outcome.issue : Outcome t → Option Diagnostic
  | .refused d .. => some d
  | _ => none

def Outcome.columns : Outcome t → List OutputColumn
  | .refused .. => []
  | .builtin .. => [⟨s.label,⟨.text,true⟩,ScalarType.text.defaultCollation⟩]
  | .user _ result => [{result.column with name := s.label}]

theorem Outcome.single (o : Outcome t) (ok : o.issue = none) :
    ∃ col, o.columns = [col] ∧ col.name = s.label := by
  cases o <;> simp_all [issue,columns]

theorem Outcome.publicBody (o : Outcome t) (ok : o.issue = none)
    (applicable : ¬ noCandidate t.decision) :
    ∃ ts flags, t.decision.inputs = some (ts,flags) ∧
      Certificate .basicV37 [] s.installed.routine (StockCall.caller ts) := by
  cases o with
  | refused => contradiction
  | builtin choice picked =>
    cases choice with
    | stock _ _ _ _ _ failed => exact (applicable failed).elim
    | _ => contradiction
  | user _ result => exact ⟨_,_,result.bound,result.body⟩

def Outcome.fields (o : Outcome t) : List (String × Json) :=
  let (schema,reason) := match o with
    | .refused _ _ (.installed choice _) _ | .user choice _ => (some "public",choice.label)
    | .builtin .. => (some "pg_catalog","variadic-any")
    | _ => (none,"no-match")
  [("stockSelection",Json.mkObj [("name",toJson s.name),("schema",toJson schema),("reason",toJson reason)])]

private def site? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × Site reg query) := do
  let (name,label) ← single? q
  let doc ← (Json.parse schema).toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg)])
  let original ← (PostgresGrammar.parse query).toOption
  if clean : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
    match parsed : Advanced.parse query with
    | .ok (.query tree) =>
      guard (tree == q)
      if target : single? tree = some (name,label) then
        let ⟨trial,qualified⟩ ← (SearchPath.qualify? name (.query tree)).attach
        let sql := renderPostgres trial
        let caller := RegisteredTargets.caller reg sql
        let installed ← RegisteredTargets.resolveProgram? caller sql name
        let registry ← SearchPath.registration? installed.routine caller
        let request ← request? installed.routine sql
        if ok : (request.tree == trial) = true ∧ request.cmd.name = name ∧ installed.routine.name = name then
          let s : Site reg query := ⟨original,clean,tree,parsed,name,label,target,trial,qualified,
            installed,registry,request,ok.1,ok.2.1,ok.2.2⟩
          return ⟨reg,s⟩
      none
    | _ => none
  none

def check? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × (s : Site reg query) × (t : Trial s) × Outcome t) := do
  let ⟨reg,s⟩ ← site? schema query q
  let inputs ← inputs? s.requested
  let ⟨d,evaluated⟩ ← (decide? inputs.call).attach
  let t : Trial s := ⟨inputs,d,evaluated⟩
  return ⟨reg,s,t,← outcome? t⟩

/-- A public unnest(anyarray) has exactly the stock array signature.
The earlier pg_catalog entry therefore keeps the positional call.
Use the set-returning checker on the original, unqualified query. -/
structure ArrayScan (s : Site reg query) where
  name : s.name = "unnest"
  array : ((inputArgs s.installed.routine).map (fun a => polyType? a.type) ==
    [some ⟨false,.array⟩]) = true
  plain : PositionalArguments.variadic s.installed.routine = false
  positional : s.requested.cmd.namedArguments = []
  stock : stockNames? s.installed.routine = some ["tsvector"]
  result : SetReturningContract.Certificate .basicV37 [] [] s.tree

def arrayScan? (schema query : String) (q : Advanced.Query) :
    Option ((reg : Json) × (s : Site reg query) × ArrayScan s) := do
  let ⟨reg,s⟩ ← site? schema query q
  if ok : s.name = "unnest" ∧
      ((inputArgs s.installed.routine).map (fun a => polyType? a.type) == [some ⟨false,.array⟩]) = true ∧
      PositionalArguments.variadic s.installed.routine = false ∧
      s.requested.cmd.namedArguments = [] ∧ stockNames? s.installed.routine = some ["tsvector"] then
    let result ← (SetReturningContract.check 1024 .basicV37 [] [] s.tree).toOption
    return ⟨reg,s,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2,result⟩
  none

end SQLean.RoutineContract.RegisteredOverload
