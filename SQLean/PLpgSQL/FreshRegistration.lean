import SQLean.PostgresScript.PLDefinition
import SQLean.InitialCatalog.Creation
import SQLean.CallContract.Json
import SQLean.DDLContract.SchemaCreate

/-! A projection for registering PL/pgSQL declarations under an ordinary
role. The caller closes the application schemas and the routine name.
The stock language, validator and system types are the same ones used
by the initial catalog. A source must pass the stored-body compiler. -/
namespace SQLean.PLpgSQL.FreshRegistration
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

/-- The lists describe *application* objects. The stock system schemas and
their objects are implicit. An optional pg_temp entry denotes a fresh private
namespace with an explicit TEMP privilege. -/
def compatible (ns : TableNamespace.State) (reg : CallContract.Registry)
    (d : RoutineDeclaration) : Bool :=
  TableNamespace.wellFormed ns && ns.creationSchema == "public" &&
  ns.searchPath == ["public"] && ns.namespaces.all (["public","pg_temp"].contains ·) &&
  ns.types.isEmpty && ns.relations.isEmpty &&
  (d.schema != some "pg_temp" || ns.namespaces.contains "pg_temp") &&
  reg.searchPath == ["public"] && reg.wellFormed &&
  reg.definitions.all (fun r => r.schema == some "public" && r.name != d.name)

def read? (env : String) : Option (TableNamespace.State × CallContract.Registry) := do
  let fields ← (Json.parse env >>= Json.getObj?).toOption
  guard (fields.get? "tables" == some (Json.arr #[]) &&
    fields.toList.all (fun f => ["tables","tableNamespace","routineRegistry","rawModeVariables"].contains f.1) &&
    (fields.get? "rawModeVariables").all (· == Json.arr #[]))
  let some names ← (DDLContract.SchemaCreate.decode env).toOption | none
  let some reg ← (CallContract.decodeRegistry env).toOption | none
  return (names,reg)

def project? (names : TableNamespace.State) (d : RoutineDeclaration) : Option State := do
  let stock ← if d.schema == some "pg_temp" then InitialCatalog.temporaryPLCreation? d
    else InitialCatalog.creation? d
  -- This name stands for the current role. It must never be emitted as
  -- the owner or used to approve a change of session authorization.
  return {stock with actor := "sqlean_author", superuser := false, createSchemas := names.createSchemas.filter stock.schemas.contains}

structure Input (env source : String) (r : Routine) where
  names : TableNamespace.State
  registry : CallContract.Registry
  parsed : Advanced.parse source = .ok (.routine r)
  header : RoutineDeclaration
  extracted : Advanced.quotedRoutineHeader? source = some header
  decoded : read? env = some (names,registry)
  closed : compatible names registry header = true
  state : State
  projected : project? names header = some state

theorem Input.vacant (i : Input env source r) :
    ∀ old ∈ i.registry.definitions, old.name ≠ i.header.name := by
  have ok := i.closed
  simp only [compatible,Bool.and_eq_true,List.all_eq_true] at ok
  intro old mem
  exact bne_iff_ne.mp (ok.2 old mem).2

def Input.run (i : Input env source r) :=
  registerPL source r (some i.state) [] 1024 i.parsed

structure Installed (i : Input env source r) where
  cert : RegisteredPL source r (some i.state)
  checked : i.run = .ok cert
  enabled : cert.registration.before.checkFunctionBodies = true

/-- Compilation is of the exact extracted AS string. Invocation is a
separate obligation, even when the declaration can be installed. -/
theorem Installed.stored {i : Input env source r} (ok : Installed i) :
    Nonempty (StoredPLDefinition source r i.header (some i.state)
      ok.cert.registration.certificate.row.source) := by
  have eq := Option.some.inj (i.extracted.symm.trans ok.cert.header)
  rw [eq]
  exact ok.cert.compiled ok.enabled

theorem Installed.identity {i : Input env source r} (ok : Installed i) :
    ok.cert.registration.certificate.row.name = i.header.name ∧
    ok.cert.registration.certificate.row.schema ∈ i.names.createSchemas := by
  have h := ok.cert.registration.certificate.create
  have bound := Option.some.inj ok.cert.registration.supplied
  have same := congrArg State.createSchemas bound
  have rights : ∀ n ∈ i.state.createSchemas, n ∈ i.names.createSchemas := by
    have observed := i.projected
    simp only [project?,bind,Option.bind,pure] at observed
    split at observed <;> split at observed
    all_goals first | contradiction | rw [← Option.some.inj observed]
    all_goals exact fun _ present => (List.mem_filter.mp present).1
  rw [← same] at h
  have eq := Option.some.inj (i.extracted.symm.trans ok.cert.header)
  exact ⟨ok.cert.registration.certificate.name.trans (congrArg (·.name) eq.symm), rights _ h⟩

theorem no_authority {i : Input env source r} (missing : i.names.createSchemas = []) :
    ¬ Nonempty (Installed i) := by
  rintro ⟨ok⟩
  have h := ok.identity.2
  rw [missing] at h
  contradiction

theorem Installed.unique {i : Input env source r} (a b : Installed i) :
    a.cert = b.cert := by
  exact Except.ok.inj (a.checked.symm.trans b.checked)

structure Refused (i : Input env source r) where
  diagnostic : SelectContract.Diagnostic
  checked : i.run = .error (.invalid diagnostic)

/-- Within this compiler profile a refusal cannot produce an inserted row. -/
theorem Refused.excludes {i : Input env source r} (bad : Refused i) : ¬ Nonempty (Installed i) := by
  rintro ⟨ok⟩
  have h := ok.checked
  rw [bad.checked] at h
  contradiction

inductive Decision (i : Input env source r) where
  | accept (ok : Installed i)
  | reject (bad : Refused i)

def check? (env source : String) (r : Routine) : Option ((a : Routine) × (i : Input env source a) × Decision i) := do
  match decoded : read? env with
  | none => none
  | some (names,reg) =>
    match parsed : Advanced.parse source with
    | .ok (.routine a) =>
      if a == r then
        match header : Advanced.quotedRoutineHeader? source with
        | none => none
        | some d =>
          if compatibleState : compatible names reg d = true then
            match chosen : project? names d with
            | none => none
            | some st =>
              let i : Input env source a := ⟨names,reg,parsed,d,header,decoded,compatibleState,st,chosen⟩
              match outcome : i.run with
              | .ok cert =>
                if enabled : cert.registration.before.checkFunctionBodies = true then
                  return ⟨a,i,.accept ⟨cert,outcome,enabled⟩⟩
                none
              | .error (.invalid diagnostic) =>
                guard (diagnostic.code.startsWith "postgresql.")
                return ⟨a,i,.reject ⟨diagnostic,outcome⟩⟩
              | _ => none
          else none
      else none
    | _ => none

def Installed.report {i : Input env source r} (ok : Installed i) : Json :=
  let row := ok.cert.registration.certificate.row
  Json.mkObj [("name",toJson row.name),("args",toJson row.args),("schema",toJson row.schema),
    ("result",toJson row.result),("set",toJson row.setResult),("kind",toJson row.kind)]

def conditions := [
  "The application namespace inventory and public routine registry are complete. PostgreSQL 16.15 system catalogs, public type usage, trusted PL/pgSQL and its validator are stock. The current ordinary role has the listed schema privileges and check_function_bodies is on.",
  "An explicit pg_temp entry represents a fresh private namespace. Its CREATE privilege represents database TEMP permission. No event triggers or concurrent catalog changes intervene.",
  "This judgment is for creation only. Function calls, deferred SQL analysis and execution require their own checks."]

end SQLean.PLpgSQL.FreshRegistration
