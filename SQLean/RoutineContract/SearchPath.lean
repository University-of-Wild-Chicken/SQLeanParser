import SQLean.RoutineContract.NamedArguments
import SQLean.CallContract.Json
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types

/-! Resolve an unqualified SQL routine application against an explicit
singleton installation. The caller, including the complete FROM item or
VALUES source, still passes through the ordinary named argument checker. -/
namespace SQLean.RoutineContract.SearchPath
open Advanced NamedArguments
open Lean (Json toJson)

/-- With the sole user routine already known to have a non-stock
name, stock scalar calls in the argument list have no competitors. -/
private def stockActual : Advanced.Expr → Advanced.Expr
  | .call ["point"] args => .call ["pg_catalog","point"] args
  | .call ["to_date"] args => .call ["pg_catalog","to_date"] args
  | .array xs => .array (xs.map stockActual)
  | .cast e ty => .cast (stockActual e) ty
  | other => other

private def stockArgument : Advanced.CallArgument → Advanced.CallArgument
  | .positional e => .positional (stockActual e)
  | .named n e spelling => .named n (stockActual e) spelling

private def application? (name : Name) : Advanced.Expr → Option Advanced.Expr
  | .call [n] args => do
    guard (n == name)
    return .call ["public",n] (args.map stockActual)
  | .namedCall [n] args => do
    guard (n == name)
    return .namedCall ["public",n] (args.map stockArgument)
  | .pgScalar (.quantifiedCall .variadic [n] labels []) args => do
    guard (n == name)
    return .pgScalar (.quantifiedCall .variadic ["public",n] labels []) (args.map stockActual)
  | _ => none

private def qualifyTarget : Advanced.SelectItem → Advanced.SelectItem
  | .expression (.call ["pg_typeof"] [arg]) label =>
    .expression (.call ["pg_catalog","pg_typeof"] [arg]) label
  | x => x

/-- Change only routine paths. The complete registry and stock-first
path also admit pg_typeof in a range projection, since the sole public
function cannot have that name. Keep the arguments in written order
and preserve every table alias and column reference. -/
def qualify? (name : Name) : Advanced.Statement → Option Advanced.Statement
  | .procedureCall c => do
    guard (c.schema.isNone && c.name == name)
    return .procedureCall {c with schema := some "public", arguments := c.arguments.map stockActual}
  | .query q => do
    let .select s := q.body | none
    let resolved ← match s.source with
      | some (.rangeFunction e a ns lateral ord) => do
        let f ← application? name e
        pure {s with items := s.items.map qualifyTarget, source := some (.rangeFunction f a ns lateral ord)}
      | some (.functionTable spec [e]) => do
        let f ← application? name e
        pure {s with items := s.items.map qualifyTarget, source := some (.functionTable spec [f])}
      | _ => do
        let [.expression e label] := s.items | none
        let f ← application? name e
        pure {s with items := [.expression f label]}
    return .query {q with body := .select resolved}
  | _ => none

/-- An explicit registry attests the entire installed definition. Stock name collisions include one-argument type
coercions. An unqualified CREATE is installed in public for this profile. -/
structure Registration (r : Routine) (doc : Json) where
  publicSchema : r.schema.getD "public" = "public"
  registry : CallContract.Registry
  decoded : CallContract.decodeRegistry doc.compress = .ok (some registry)
  path : registry.searchPath = ["public"]
  installed : Routine
  only : registry.definitions = [installed]
  schema : installed.schema = some "public"
  sameName : installed.name = r.name
  sameDefinition : (installed == {r with schema := some "public"}) = true
  noType : r.name ∉ InitialCatalog.catalogNames

def registration? (r : Routine) (doc : Json) : Option (Registration r doc) := do
  match decoded : CallContract.decodeRegistry doc.compress with
  | .ok (some registry) =>
    match only : registry.definitions with
    | [installed] =>
      if fit : r.schema.getD "public" = "public" ∧ registry.searchPath = ["public"] ∧
          installed.schema = some "public" ∧ installed.name = r.name ∧
          (installed == {r with schema := some "public"}) = true ∧
          r.name ∉ InitialCatalog.catalogNames then
        let ⟨ns,path,schema,name,definition,noType⟩ := fit
        return ⟨ns,registry,decoded,path,installed,only,schema,name,definition,noType⟩
      none
    | _ => none
  | _ => none

structure Installation (r : Routine) (doc : Json) extends Registration r doc where
  noRoutine : r.name ∉ InitialCatalog.routineNames

def installation? (r : Routine) (doc : Json) : Option (Installation r doc) := do
  if unique : r.name ∉ InitialCatalog.routineNames then return ⟨← registration? r doc,unique⟩
  none

structure Witness (doc : Json) (source : String) (request : Request r sql)
    extends Installation r doc where
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  written : Advanced.Statement
  parsed : Advanced.parse source = .ok written
  qualified : Advanced.Statement
  resolved : qualify? r.name written = some qualified
  roundTrip : (request.tree == qualified) = true
  picked : request.cmd.name = r.name
  selected : request.cmd.schema = some "public"

/-- The written call and its qualified counterpart expose the identical
single candidate before matching argument names, defaults and types. -/
theorem Witness.visible {r : Routine} {q : Request r sql} (w : Witness doc source q) :
    CallContract.visibleNamed w.registry {q.cmd with schema := none} = [w.installed] ∧
    CallContract.visibleNamed w.registry q.cmd = [w.installed] := by
  simp [CallContract.visibleNamed,List.singleton,w.only,w.path,w.schema,w.sameName,w.picked,w.selected]

theorem Witness.unique {r : Routine} {q : Request r sql} (w : Witness doc source q)
    (other : Witness doc source p) : w.installed = other.installed := by
  have reg := Option.some.inj (Except.ok.inj (w.decoded.symm.trans other.decoded))
  have one := w.only
  rw [reg,other.only] at one
  exact (List.cons.inj one).1.symm

structure Selection (r : Routine) (doc : Json) (source : String) where
  sql : String
  request : Request r sql
  search : Option (Witness doc source request)
  direct : search.isNone → source = sql

def select? (r : Routine) (doc : Json) (source : String) : Option (Selection r doc source) := do
  let direct := Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson source)]
  if doc == direct then return ⟨source,← request? r source,none,fun _ => rfl⟩
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard (doc == direct.setObjVal! "routineRegistry" reg && r.body.sql?.isSome)
  let installed ← installation? r doc
  let original ← (PostgresGrammar.parse source).toOption
  if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok written =>
      match resolved : qualify? r.name written with
      | some qualified =>
        let sql := renderPostgres qualified
        let request ← request? r sql
        if ok : (request.tree == qualified) = true ∧ request.cmd.name = r.name ∧
            request.cmd.schema = some "public" then
          let w : Witness doc source request :=
            ⟨installed,original,raw,written,parsed,qualified,resolved,ok.1,ok.2.1,ok.2.2⟩
          return ⟨sql,request,some w,by simp⟩
        none
      | _ => none
    | _ => none
  none

def Selection.fields {r : Routine} (s : Selection r doc source) : List (String × Json) :=
  s.search.toList.map fun w => ("routineLookup",Json.mkObj [
    ("searchPath",toJson ["pg_catalog","public"]),("schema",toJson w.installed.schema),
    ("name",toJson w.installed.name),("qualifiedCall",toJson s.sql)])

def Selection.conditions (s : Selection r doc source) : List String :=
  if s.search.isSome then
    ["The complete public routineRegistry contains this one SQL routine. The stock pg_catalog precedes public. No extra types, casts, operators or temporary objects affect lookup."]
  else []

end SQLean.RoutineContract.SearchPath
