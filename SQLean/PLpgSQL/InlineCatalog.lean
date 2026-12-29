import SQLean.PLpgSQL.ServerCommands
import SQLean.PLpgSQL.TemporaryRandom
import SQLean.PLpgSQL.CurrentOwner
import SQLean.PLpgSQL.InlinePopulation
import SQLean.PLpgSQL.DatabaseLocale
import SQLean.IndexContract.Lookup

/-! Conditional first use of anonymous PL/pgSQL blocks. Only a complete
projection of the command sequence can introduce a catalog. An explicit
inventory uses the ordinary entry checker instead. -/
namespace SQLean.PLpgSQL.InlineCatalog
open Advanced
open Lean (Json toJson)

private def serverEnvironment {p} (w : ServerCommands.Open p) : Json := Id.run do
  let actor := "sqlean_test"
  let wrappers := w.plans.map fun plan => match plan.template.action with
    | .create _ _ wrapper => wrapper
    | .alter => "postgres_fdw"
  let upstream := w.plans.filterMap fun plan => match plan.template.action with
    | .alter => some plan.template.target
    | _ => none
  let initial : ForeignContract.State := ⟨actor,actor,[actor],true,
    wrappers.eraseDups.map (fun n => ⟨n,actor,none,none,[],true⟩),
    upstream.eraseDups.map (fun n => ⟨n,actor,"postgres_fdw",none,none,[("dbname","template1")],true⟩),[]⟩
  let session : ServerCommands.Session := ⟨"postgres",some 5432⟩
  return Json.mkObj [("tables",.arr #[]),("plpgsqlServerSession",toJson session),
    ("foreignState",toJson initial)]

private def db : DatabaseLocale.Database := ⟨"postgres","UTF8","c","C","C",none⟩

/-- No version is read by the program. A provider's actual version and
the allocated OID are hidden from the projected observation. -/
private def inventory (name : Name) : CollationDefinitionContract.State :=
  {names := ⟨"postgres","sqlean_test",true,["pg_catalog","public"],["pg_catalog","public"],
              ["public"],["public"],some "public"⟩
   encoding := "UTF8", closedNames := [name], rows := [], fresh := [16384]
   providers := [⟨"i",none,none,some "C",none,some "C",none,true,none⟩]}

structure Locale (p : PLProgram) where
  source : DatabaseLocale.Open p
  sql : String
  expanded : DatabaseLocale.evaluate p db = some sql
  command : CreateCollation
  parsed : DynamicStatement.parse? sql = some (.createCollation command)
  checked : CollationDefinitionContract.Certificate (some (inventory source.plan.name)) command
  row : CollationDefinitionContract.Row
  exactRow : checked.after.rows = [row]

private def locale? (w : DatabaseLocale.Open p) : Option (Locale p) := do
  match text : w.plan.command db with
  | none => none
  | some sql =>
    match parsed : DynamicStatement.parse? sql with
    | some (.createCollation cmd) =>
      let checked ← (CollationDefinitionContract.check (some (inventory w.plan.name)) cmd 256).toOption
      match after : checked.after.rows with
      | [row] => return ⟨w,sql,(w.correct db).trans text,cmd,parsed,checked,row,after⟩
      | _ => none
    | _ => none

/-- A successful typed expansion determines the DDL up to its literal.
The random value and its order need never be chosen by this checker. -/
theorem arbitraryDraw {p schema} (w : TemporaryRandom.Open p) (e : TemporaryRandom.Entry p schema)
    (empty : e.state.relations = []) :
    e.issue = none ∧ (DynamicStatement.parse? e.sql ==
      some (TemporaryRandom.shape w.plan.table w.plan.column e.value)) = true := by
  have h := Option.some.inj (e.program.complete.symm.trans w.complete)
  constructor
  · simp [TemporaryRandom.Entry.issue, TemporaryRandom.Entry.occupied, empty]
  · rw [← h]
    exact e.checked

inductive Derivation (p : PLProgram) where
  | servers (w : ServerCommands.Open p)
      (execution : ServerCommands.Execution p (serverEnvironment w).compress)
  | locale (cert : Locale p)
  | temporary (w : TemporaryRandom.Open p)
  | owner (w : CurrentOwner.Open p)
      (absent : InitialCatalog.roleNames.contains w.role = false)
      (parsed : CurrentOwner.parse? (CurrentOwner.generated "postgres" w.role) =
        some ⟨"postgres",.owner (.named w.role)⟩)
  | explained (w : InlinePopulation.Open p) (first : InlinePopulation.Action)
      (head : w.actions.head? = some first)
      (missing : InitialCatalog.relationNames.contains first.source = false)

private def derive? (p : PLProgram) : Option (Derivation p) := do
  if let some w := DatabaseLocale.certify p then return .locale (← locale? w)
  if let some w := TemporaryRandom.certify p then return .temporary w
  if let some w := CurrentOwner.certify p then
    if h : InitialCatalog.roleNames.contains w.role = false then
      if parsed : CurrentOwner.parse? (CurrentOwner.generated "postgres" w.role) =
          some ⟨"postgres",.owner (.named w.role)⟩ then
        return .owner w h parsed
    none
  if let some w := InlinePopulation.certify p then
    match h : w.actions.head? with
    | some a =>
      if absent : InitialCatalog.relationNames.contains a.source = false then
        return .explained w a h absent
      none
    | none => none
  let w ← ServerCommands.certify p
  return .servers w (← ServerCommands.execute? w (serverEnvironment w).compress)

structure Report where
  issue : Option SelectContract.Diagnostic
  conditions : List String
  json : Json

private def report (requirements : Json) (issue : Option SelectContract.Diagnostic)
    (assumption : String) (fields : List (String × Json)) : Report :=
  ⟨issue,["PostgreSQL 16.15, UTF8 database postgres, bootstrap superuser sqlean_test, implicit pg_catalog before public, no shadowing, event triggers or concurrent DDL.",assumption],
    Json.mkObj ([("requirements",requirements),("sqlstate",toJson (issue.map fun d =>
      (d.code.dropPrefix "postgresql.").toString))] ++ fields)⟩

def Derivation.reportFor : Derivation p → Report
  | .servers w e =>
    report w.report e.issue
      "The session, validator-free wrappers and preexisting local servers are exactly as displayed. DDL is permitted. Only local catalogs are accessed."
      (("environment",serverEnvironment w) :: e.fields)
  | .locale e =>
    let l := e.row.locale
    report e.source.report none
      "The current database uses libc C/C. The public collation name is free. Both libc and ICU accept C. The assigned OID and provider version are outside the observation."
      [("sql",toJson e.sql),("database",toJson db),("collation",Json.mkObj [
        ("schema",toJson e.row.schema),("name",toJson e.row.name),("owner",toJson e.row.owner),
        ("provider",toJson l.provider),("encoding",toJson l.encoding),("collate",toJson l.collate),
        ("ctype",toJson l.ctype),("icu",toJson l.icu),("deterministic",toJson l.deterministic)])]
  | .temporary w =>
    report w.report none
      "Empty temporary namespace and CREATE TEMP privilege. Unshadowed generate_series, random, string_agg, format and text comparison. The non-null aggregate is quoted as one text literal in the indicated CHECK. Its value and order are arbitrary."
      [("temporary",Json.mkObj [("table",toJson w.plan.table),("column",toJson w.plan.column),
        ("count",toJson w.plan.count),("dropAtCommit",toJson true)])]
  | .owner w _ _ =>
    report w.report (some ⟨"postgresql.42704","The requested database owner is absent"⟩)
      "The effective role inventory is the bootstrap inventory. The named recipient is absent."
      [("sql",toJson (CurrentOwner.generated "postgres" w.role)),("missingRole",toJson w.role)]
  | .explained w first _ _ =>
    report w.report (some ⟨"postgresql.42P01","The first generated EXPLAIN source is absent"⟩)
      "No views, system objects or temporary relations supply the missing source. Processing stops at the first failed command."
      [("failedAt",toJson 1),("completed",toJson 0),("missingRelation",toJson first.source)]

def check? (schema : String) (p : PLProgram) : Option Report := do
  guard (IndexContract.Lookup.compact schema)
  let .ok obj := Json.parse schema >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  return (← derive? p).reportFor

end SQLean.PLpgSQL.InlineCatalog
