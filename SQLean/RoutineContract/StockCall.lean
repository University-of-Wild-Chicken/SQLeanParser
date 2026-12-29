import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.DeclaredRange
import SQLean.InitialCatalog.Creation

/-! Two interactions with the stock function namespace. A scalar
application can be inspected by pg_typeof. For a stock variadic ANY
candidate the public function must actually win overload selection. -/
namespace SQLean.RoutineContract.StockCall
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

inductive Mode where
  | inspect | overload
  deriving BEq

structure Plan where
  mode : Mode
  expr : Advanced.Expr
  name : Name

def plan? (r : Routine) (stmt : Advanced.Statement) : Option Plan := do
  let .query q := stmt | none
  let .select s := q.body | none
  let [.expression e alias] := s.items | none
  guard (alias.all exactIdentifier && q == {body := .select {items := s.items}})
  match e with
  | .call ["pg_typeof"] [inner] | .call ["pg_catalog","pg_typeof"] [inner] =>
    return ⟨.inspect,inner,alias.getD "pg_typeof"⟩
  | _ =>
    guard (r.name == "concat")
    return ⟨.overload,e,alias.getD r.name⟩

def Plan.single (p : Plan) : Advanced.Statement :=
  .query {body := .select {items := [.expression p.expr none]}}

variable {r : Routine} {sql : String} {call : Call r sql}

def stock? (r : Routine) : Option (List LanguageRoutineContract.Identity) := do
  let state ← InitialCatalog.polymorphicCreation? (PostgresScript.inlineHeader r)
  return state.existing

/-- Compare only with the closed pg_catalog variadic ANY signature.
For explicit VARIADIC the stock unary signature has the wrong arity.
For expansion a known text argument contributes an exact match. An
unknown string selects the string category over the pseudo-category.
Neither rule establishes applicability of the remaining arguments. -/
inductive Preference (c : Call r sql) where
  | explicit (packed : c.cmd.variadic = true) (two : c.values.length = 2)
  | text (first : c.values.head?.bind (·.type) = some .text)
  | string (literal : (c.values.head?.map Value.unknownString) = some true)

inductive Selection (c : Call r sql) : Mode → Type where
  | inspect (unique : r.name ∉ InitialCatalog.routineNames) : Selection c .inspect
  | overload (closed : stock? r = some [⟨"pg_catalog","concat",[2276]⟩])
      (family : PositionalArguments.variadicFamily? r = some false)
      (fixed : ((inputArgs r).dropLast.mapM fun a => routineType a.type) = some [.text])
      (positional : c.cmd.namedArguments = [])
      (arity : 2 ≤ c.values.length) (winner : Preference c) : Selection c .overload

def select? (c : Call r sql) : (mode : Mode) → Option (Selection c mode)
  | .inspect => do
    if unique : r.name ∉ InitialCatalog.routineNames then return .inspect unique
    none
  | .overload => do
    if fit : stock? r = some [⟨"pg_catalog","concat",[2276]⟩] ∧
        PositionalArguments.variadicFamily? r = some false ∧
        ((inputArgs r).dropLast.mapM fun a => routineType a.type) = some [.text] ∧
        c.cmd.namedArguments = [] ∧ 2 ≤ c.values.length then
      let ⟨closed,family,fixed,positional,arity⟩ := fit
      let prefer : Preference c → Selection c .overload := .overload closed family fixed positional arity
      if packed : c.cmd.variadic = true ∧ c.values.length = 2 then return prefer (.explicit packed.1 packed.2)
      if text : c.values.head?.bind (·.type) = some .text then return prefer (.text text)
      if str : (c.values.head?.map Value.unknownString) = some true then return prefer (.string str)
    none

def caller (ts : List ScalarType) : PLpgSQL.Caller := {routineInvocationTypes := some ts}

structure Checked (r : Routine) (doc : Json) (source : String) where
  registry : SearchPath.Registration r doc
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  stmt : Advanced.Statement
  parsed : Advanced.parse source = .ok stmt
  plan : Plan
  shape : plan? r stmt = some plan
  qualified : Advanced.Statement
  resolved : SearchPath.qualify? r.name plan.single = some qualified
  call : Call r (renderPostgres qualified)
  exactParse : (call.tree == qualified) = true
  chosen : Selection call plan.mode
  decision : Decision call
  applicable : decide? call = some decision
  types : List ScalarType
  flags : List Bool
  inputs : decision.inputs = some (types,flags)
  concrete : Routine
  specialized : invocationRoutine r (some types) (arrayPolymorphic r) = .ok concrete
  column : OutputColumn
  projection : DeclaredRange.result? concrete = some [column]
  valid : Certificate .basicV37 [] r (caller types)

theorem Checked.admitted (c : Checked r doc source) :
    c.decision.issue = none ∧ c.decision.conversions = true := by
  exact ⟨c.decision.ready.mpr (by simp [c.inputs]),conversions_checked c.applicable⟩

def check? (r : Routine) (doc : Json) (source : String) : Option (Checked r doc source) := do
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson source),
    ("routineRegistry",reg)] && r.body.sql?.isSome && (r.result matches .scalar _) && !anonymousSqlRecord r)
  match parsed : Advanced.parse source with
  | .ok stmt =>
    match shape : plan? r stmt with
    | some p =>
      let registry ← SearchPath.registration? r doc
      let original ← (PostgresGrammar.parse source).toOption
      if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
        match resolved : SearchPath.qualify? r.name p.single with
        | some q =>
          let c ← NamedArguments.read? r (renderPostgres q)
          if exactParse : (c.tree == q) = true then
            let chosen ← select? c p.mode
            match applicable : decide? c with
            | some d =>
              match inputs : d.inputs with
              | some (types,flags) =>
                match specialized : invocationRoutine r (some types) (arrayPolymorphic r) with
                | .ok concrete =>
                  match projection : DeclaredRange.result? concrete with
                  | some [col] =>
                    let proof ← (RoutineContract.check .basicV37 [] r 1024 (caller types)).toOption
                    return ⟨registry,original,raw,stmt,parsed,p,shape,q,resolved,c,exactParse,chosen,
                      d,applicable,types,flags,inputs,concrete,specialized,col,projection,proof.down⟩
                  | _ => none
                | .error _ => none
              | none => none
            | none => none
          none
        | none => none
      none
    | none => none
  | _ => none

def Selection.label : {mode : Mode} → Selection call mode → String
  | _, .inspect _ => "pg_typeof"
  | _, .overload _ _ _ _ _ (.explicit ..) => "explicit-array"
  | _, .overload _ _ _ _ _ (.text ..) => "exact-text"
  | _, .overload _ _ _ _ _ (.string ..) => "string-category"

def Checked.report (c : Checked r doc source) : Json :=
  let result := UnknownArguments.label c.column.type.base
  let mode := c.chosen.label
  Json.mkObj [("selection",toJson mode),("schema",toJson "public"),("name",toJson r.name),
    ("namedCall",c.decision.report),("resultType",toJson result),("column",toJson c.plan.name),
    ("columnType",toJson (if c.plan.mode == .inspect then "regtype" else result))]

def conditions := [
  "The complete public registry contains this SQL function. Stock PostgreSQL 16.15 pg_catalog precedes public, including pg_typeof(any) and concat(VARIADIC any).",
  "No additional types, operators, casts or temporary objects affect selection. Privileges, argument evaluation, runtime values and effects remain external."]

end SQLean.RoutineContract.StockCall
