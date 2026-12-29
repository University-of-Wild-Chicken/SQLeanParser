import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.Objects
import SQLean.DDLContract.TableStorage

/-! Resolve deferred, guarded heap declarations, text search targets and
collation copy sources against a stated initial inventory. A supplied table
list does not itself imply that the target namespace is vacant. -/
namespace SQLean.InitialCatalog.DefinitionLookup
open Advanced
open Lean (Json toJson)

private def guarded (c : Advanced.CreateTable) : Bool :=
  c.ifNotExists && c.schema.isNone && TableNamespace.idOK c.name &&
  c.columns.isEmpty && c.constraints.isEmpty && c.options.partitionBy.isNone

def relevant : Advanced.Statement → Bool
  | .createTable c => guarded c
  | .textSearch _ => true
  | .createCollation c => (c.source matches .copy _)
  | _ => false

private def site (c : Advanced.CreateTable) := c.options.persistence == .temporary
private def names (c : Advanced.CreateTable) := tableNamespace (site c)
private def physical (c : Advanced.CreateTable) :=
  {storage (site c) with lz4 := some true, builtinOpclasses := some true}
private def profile (c : Advanced.CreateTable) :=
  SelectContract.Profile.basicV37.withCollations (CreateTable.declaredCollations c)

inductive Judgment : Advanced.Statement → Type where
  | registered (c : Advanced.CreateTable)
      (step : DDLContract.TableStorage.Certificate (profile c) [] [] (names c) (physical c) c)
      (row : DDLContract.TableStorage.Stored) (placed : step.result.storage.stored = [row])
      (table : CatalogTable) (created : step.result.tables = [table]) :
      Judgment (.createTable c)
  | refused (c : Advanced.CreateTable) (code : String)
      (h : DDLContract.TableStorage.Refuted (profile c) [] [] (names c) (physical c) c code) :
      Judgment (.createTable c)
  | missing (s : Advanced.Statement) (code : String)
      (h : Objects.evaluate s = some (.error code)) : Judgment s

theorem refused_excludes_creation {c : Advanced.CreateTable} {code : String}
    (h : DDLContract.TableStorage.Refuted (profile c) [] [] (names c) (physical c) c code) :
    ¬ Nonempty (DDLContract.TableStorage.Certificate (profile c) [] [] (names c) (physical c) c) := by
  rintro ⟨step⟩
  obtain ⟨_,failure,_⟩ := h.reason
  rw [step.transition] at failure
  contradiction

private def inspect? (s : Advanced.Statement) : Option (Judgment s) :=
  match s with
  | .createTable c => do
    match DDLContract.TableStorage.analyze (profile c) [] [] (names c) (physical c) c false with
    | .ok (.refuted code h) => return .refused c code h
    | .ok (.certified step) =>
      -- A guarded skip has no new heap or table. Require both.
      match placed : step.result.storage.stored, created : step.result.tables with
      | [r],[t] => return .registered c step r placed t created
      | _,_ => none
    | _ => none
  | other => do
    let .reject code h ← Definitions.decide? (Objects.evaluate other) | none
    return .missing other code h

private def priorCode : Advanced.Statement → String
  | .createTable _ => "ddl_shape"
  | .textSearch _ => "textsearch.catalog"
  | .createCollation _ => "create_collation.catalog"
  | _ => ""

structure Certificate (schema reason : String) (s : Advanced.Statement) where
  contextual : StandaloneUtility.accepts schema = true
  scope : relevant s = true
  pending : priorCode s = reason
  result : Judgment s

def check? (schema reason : String) (s : Advanced.Statement) : Option (Certificate schema reason s) := do
  if h : StandaloneUtility.accepts schema = true ∧ relevant s = true ∧ priorCode s = reason then
    return ⟨h.1,h.2.1,h.2.2,← inspect? s⟩
  else none

def Certificate.issue (c : Certificate schema reason s) : Option String :=
  match c.result with
  | .registered .. => none
  | .refused _ code _ | .missing _ code _ => some code

def Certificate.unchanged (c : Certificate schema reason s) : Bool := c.issue.isSome

def Certificate.conditions (_ : Certificate schema reason s) : List String :=
  ["PostgreSQL 16.15 in database postgres with the bootstrap owner, default search path, empty public and temporary namespaces, UTF8 and no added objects. Each command runs independently before commit, without concurrent DDL, event hooks or resource failures."] ++
  match s with
  | .createTable _ =>
    ["The table target is vacant. Stock heap methods, tablespaces, LZ4, types and relations apply. The owner has CREATE and TEMP. pg_temp identifies the backend's logical temporary schema."]
  | .textSearch _ => ["Only stock dictionaries and configurations exist, all in pg_catalog."]
  | _ => ["The stock UTF8 collation and schema inventories apply."]

def Certificate.json (c : Certificate schema reason s) : Json :=
  let kind := match s with
    | .createTable _ => "table"
    | .textSearch (.dictionary ..) => "dictionary"
    | .textSearch (.configuration ..) => "configuration"
    | _ => "collation"
  let added := match c.result with
    | .registered _ _ row _ t _ => Json.mkObj [("schema",toJson row.id.1),
        ("name",toJson row.id.2),("persistence",toJson row.persistence),
        ("onCommit",toJson row.onCommit),("columns",toJson (t.columns.map (·.name)))]
    | _ => Json.null
  Json.mkObj [("kind",toJson kind),("sqlstate",toJson c.issue),("registered",added)]

end SQLean.InitialCatalog.DefinitionLookup
