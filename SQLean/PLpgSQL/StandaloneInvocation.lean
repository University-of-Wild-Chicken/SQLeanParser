import SQLean.InitialCatalog.Types
import SQLean.PLpgSQL.InitialValidator
import SQLean.PLpgSQL.EntryFacts
import SQLean.PLpgSQL.ResolvedLocals

/-! An empty list of tables says nothing about installed procedures or types.
A first-use judgment must carry its own environment. In particular the
ordinary-role CREATE contract does not supply a stock installation. -/
namespace SQLean.PLpgSQL.StandaloneInvocation
open Advanced
open Lean (Json toJson)

private def stockRow? (source : String) (d : RoutineDeclaration) :
    Option LanguageRoutineContract.ProcRow := do
  guard (d.languages == ["plpgsql"])
  let temp := d.schema == some "pg_temp"
  let state ← if temp then InitialCatalog.temporaryPLCreation? d else InitialCatalog.creation? d
  let ctx : StatementContract.Context := {profile := .basicV37, catalog := [], languageRoutines := some state}
  match ← PostgresScript.registeredRow? source ctx 1024 with
  | .ok row => return row
  | .error (.unsupported _) =>
    guard (!temp)
    (← InitialValidator.row? source state).toOption
  | _ => none

/-- The exact text, including its header, must be accepted by the stock
validator before we reuse a first-call or firing derivation. -/
structure Installation (source : String) (r : Routine) where
  parsed : Advanced.parse source = .ok (.routine r)
  header : RoutineDeclaration
  read : Advanced.quotedRoutineHeader? source = some header
  row : LanguageRoutineContract.ProcRow
  accepted : stockRow? source header = some row

def install? (source : String) : Option ((r : Routine) × Installation source r) := do
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    let ⟨d,read⟩ ← (Advanced.quotedRoutineHeader? source).attach
    let ⟨row,h⟩ ← (stockRow? source d).attach
    return ⟨r,parsed,d,read,row,h⟩
  | _ => none

def Installation.site (_ : Installation source r) : String :=
  match RoutineContract.triggerKind? r with
  | some .data => "trigger"
  | some .event => "event"
  | _ => "call"

def Installation.report (c : Installation source r) : Json :=
  Json.mkObj [("installation","stock"),("routine",toJson c.header.name),
    ("schema",toJson (c.header.schema.getD "public"))]

private def extensionDoc (name : String) := Json.mkObj [("tables",.arr #[]),
  ("plpgsqlEntry",Json.mkObj [("installedExtension",toJson name)])]

structure Duplicate (r : Routine) (reason : String) (pending : Json) where
  evidence : EntryFacts.Evidence (.routine r) reason
  matchesPlan : (evidence.plan.report == pending) = true
  name : String
  version : String
  first : evidence.plan = .duplicateExtension name version
  execution : EntryFacts.Execution evidence (extensionDoc name).compress

def duplicate? (r : Routine) (reason : String) (pending : Json) :
    Option (Duplicate r reason pending) := do
  let e ← EntryFacts.certify (.routine r) reason
  match h : e.plan with
  | .duplicateExtension n v =>
    if same : (e.plan.report == pending) = true then
      return ⟨e,same,n,v,h,← EntryFacts.execute? e (extensionDoc n).compress⟩
    none
  | _ => none

def Duplicate.conditions (c : Duplicate r reason pending) :=
  c.evidence.plan.conditions ++ [
    "The current transaction is writable. The call runs outside parallel mode with no interfering event triggers."]

def Duplicate.report (c : Duplicate r reason pending) :=
  Json.mkObj [("environment",extensionDoc c.name),("version",toJson c.version)]

private def composite (target : String) : Catalog :=
  [{name := target, schema := some "public", columns := [
    {name := "i", type := SelectContract.ScalarType.int32.dataType}]}]

private def typeDoc (target : String) := Json.mkObj [("tables",.arr #[]),
  ("plpgsqlCompositeTypes",.arr #[Json.mkObj [("name",toJson target),("schema","public"),
    ("exposeUnqualified",toJson true),("columns",.arr #[Json.mkObj [("name","i"),("type","integer")]])]])]

/-- Use a real descriptor lookup for the named composite argument. With
a domain or scalar argument the same compiler rejection need not hold. -/
structure CompositeTarget (r : Routine) (pending : Json) where
  defect : ResolvedLocals.Rejection r
  record : defect.witness.issue.composite = some defect.target
  fresh : InitialCatalog.hasType? none defect.target = some false
  plan : (defect.pending == pending) = true
  bound : defect.applies (typeDoc defect.target) [] (composite defect.target) = true

def composite? (r : Routine) (pending : Json) : Option (CompositeTarget r pending) := do
  let d ← ResolvedLocals.compile? r
  -- An unqualified stock name binds in pg_catalog before public. A
  -- standalone composite in public cannot replace that parameter type.
  guard (RoutineContract.exactIdentifier d.target && !d.target.startsWith "_" &&
    d.target.utf8ByteSize < 63 && !InitialCatalog.relationNames.contains d.target)
  if record : d.witness.issue.composite = some d.target ∧
      InitialCatalog.hasType? none d.target = some false then
    if same : (d.pending == pending) = true then
      if bound : d.applies (typeDoc d.target) [] (composite d.target) = true then
        return ⟨d,record.1,record.2,same,bound⟩
  none

def CompositeTarget.report (c : CompositeTarget r pending) :=
  Json.mkObj [("stage","compilation"),("environment",typeDoc c.defect.target),
    ("sqlstate",toJson c.defect.witness.issue.state)]

def compositeConditions := [
  "Resolve the named input as the displayed standalone public composite with one integer field. No table, domain or shadowing type is present.",
  "PostgreSQL 16.15 reaches PL/pgSQL compilation of this definition with stock settings and no earlier errors. No body statement executes."]

end SQLean.PLpgSQL.StandaloneInvocation
