import SQLean.PLpgSQL.FreshRegistration

/-! Conditional PL/pgSQL creation from a bare table list.
The compiler checks the actual AS string with the validator enabled.
A completion supplies the namespace and registry. The first call still
has its own planning and execution obligations. -/
namespace SQLean.PLpgSQL.CreationActions
open Advanced PostgresScript.PLDefinition
open Lean (Json toJson)
open FreshRegistration

def compact (env : String) : Bool := Id.run do
  let .ok obj := Json.parse env >>= Json.getObj? | return false
  return obj.get? "tables" == some (Json.arr #[]) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

/-- A witness that the requested insertion is possible. Its effective
CREATE grants are read back from the declaration-specific projection.
In particular, ordinary functions do not need a temporary namespace. -/
def witness : String :=
  let path := toJson ["public"]
  let names := toJson ["public","pg_temp"]
  (Json.mkObj [
    ("tables",Json.arr #[]),
    ("tableNamespace", Json.mkObj [
      ("creationSchema","public"), ("namespaces",names), ("searchPath",path),
      ("createSchemas",names), ("relations",Json.arr #[]), ("types",Json.arr #[])]),
    ("routineRegistry",Json.mkObj [("searchPath",path),("definitions",Json.arr #[])])]).compress

structure Plan (env source : String) (r : Routine) where
  bare : compact env = true
  input : Input witness source r
  compiled : Installed input

def Plan.row (p : Plan env source r) := p.compiled.cert.registration.certificate.row

/-- Only facts about the caller's input are obligations. A caller may
supply unrelated public routines. Name vacancy is checked by compatible. -/
structure Binding (p : Plan env source r) (full : String) where
  names : TableNamespace.State
  registry : CallContract.Registry
  decoded : read? full = some (names,registry)
  closed : compatible names registry p.input.header = true
  rights : names.createSchemas.filter p.input.state.schemas.contains = p.input.state.createSchemas

private theorem reproject (ns other : TableNamespace.State) (d : RoutineDeclaration)
    (chosen : project? ns d = some s)
    (same : other.createSchemas.filter s.schemas.contains = s.createSchemas) :
    project? other d = some s := by
  simp only [project?,Option.bind_eq_bind,Option.bind,pure,Pure.pure] at chosen ⊢
  split at chosen <;> split at chosen
  all_goals first | contradiction | rw [← Option.some.inj chosen] at same ⊢
  all_goals simp_all only [Bool.false_eq_true,ite_true,ite_false]

def Binding.input {p : Plan env source r} (b : Binding p full) : Input full source r :=
  ⟨b.names,b.registry,p.input.parsed,p.input.header,p.input.extracted,b.decoded,b.closed,p.input.state,
    reproject _ _ _ p.input.projected b.rights⟩

def Binding.install {p : Plan env source r} (b : Binding p full) : Installed b.input :=
  ⟨p.compiled.cert,p.compiled.checked,p.compiled.enabled⟩

theorem Binding.vacant {p : Plan env source r} (b : Binding p full) :
    ∀ old ∈ b.registry.definitions, old.name ≠ p.row.name := by
  have name : p.row.name = p.input.header.name := p.compiled.identity.1
  rw [name]
  exact b.input.vacant

/-- The complete checker installs precisely the projected row. In
particular this statement is about insertion even for OR REPLACE. -/
theorem Binding.exact {p : Plan env source r} (b : Binding p full) :
    (∃ ok : Installed b.input, ok.cert.registration.certificate.row = row) ↔ row = p.row := by
  constructor
  · rintro ⟨ok,rfl⟩
    exact congrArg (fun c => c.registration.certificate.row) (ok.unique b.install)
  · rintro rfl
    exact ⟨b.install,rfl⟩

theorem Binding.validated {p : Plan env source r} (b : Binding p full) :
    p.row.schema ∈ b.names.createSchemas ∧
    Nonempty (StoredPLDefinition source r p.input.header (some b.input.state) p.row.source) :=
  ⟨b.install.identity.2,b.install.stored⟩

def check? (env source : String) (r : Routine) : Option ((a : Routine) × Plan env source a) := do
  if bare : compact env then
    let some ⟨a,i,.accept compiled⟩ := FreshRegistration.check? witness source r | none
    return ⟨a,bare,i,compiled⟩
  else none

def conditions := [
  "Supply complete application namespaces public and optionally a fresh pg_temp, public search path, no application relations or types and the indicated CREATE grants. The pg_temp grant represents TEMP permission.",
  "The complete public registry must have no overload of this name, including for OR REPLACE. PostgreSQL 16.15 system objects, default grants on types, trusted PL/pgSQL, validator and settings must match the stock projection for an ordinary role.",
  "Enable check_function_bodies. No hooks or concurrent DDL intervene. This condition checks registration only. Invocation, deferred SQL planning and execution require separate evidence."]

def Plan.json (p : Plan env source r) : Json :=
  let obligations := [Json.mkObj [("field","tableNamespace"),("type","TableNamespace.State")],
    Json.mkObj [("field","routineRegistry"),("type","CallContract.Registry")]]
  let effect := Json.mkObj [("kind","insertRoutine"),("owner","current-user"),
    ("registration",p.compiled.report),("sourceFrom","AS"),("language","plpgsql"),
    ("checkFunctionBodies",toJson true),("replaceRequested",toJson p.input.header.replace),
    ("createSchemas",toJson p.input.state.createSchemas)]
  Json.mkObj [("kind","plpgsql-creation-prerequisites"),("resolution","conditional-installation"),
    ("status","valid"),("effect",effect),("obligations",toJson obligations),("conditions",toJson conditions)]

end SQLean.PLpgSQL.CreationActions
