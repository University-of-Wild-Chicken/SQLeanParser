import SQLean.InitialCatalog.EarlyUtility
import SQLean.InitialCatalog.Objects
import SQLean.InitialCatalog.StandaloneUtility
import SQLean.RoleContract.Spec

/-! Reuse the initial catalog's first-error proofs under the explicit
empty-table profile. The table list itself says nothing about login roles
or the contents of tsearch_data. Both require extra premises. -/
namespace SQLean.InitialCatalog.UtilityState
open Advanced
open Lean (Json toJson)

inductive Failure (stmt : Advanced.Statement) where
  | stopList (file : Name) (absent : file ∉ Objects.stockStopLists)
      (first : Objects.evaluate stmt = some (.error "F0000"))
  | expiration (role : Name) (fresh : role ∉ roleNames)
      (first : (EarlyUtility.refute? stmt).map Subtype.val = some "22007")

structure Checked (schema : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  failure : Failure stmt

private def failure? (reason : String) (stmt : Advanced.Statement) : Option (Failure stmt) := do
  match stmt with
  | .searchDefinition d =>
    guard (reason == "create_text_search.catalog" && d.kind == .dictionary)
    let [o] := d.options.filter (·.name == "stopwords") | none
    let file ← (BaseTypeContract.text o).toOption
    if h : file ∉ Objects.stockStopLists then
      match first : Objects.evaluate stmt with
      | some (.error code) =>
        if he : code = "F0000" then return .stopList file h (he ▸ first)
        none
      | _ => none
    else none
  | .roleDDL ⟨_,.declaration true (.named role) [.validUntil _]⟩ =>
    guard (reason == "role.catalog" && RoleContract.ordinary role)
    if h : role ∉ roleNames ∧ (EarlyUtility.refute? stmt).map Subtype.val = some "22007" then
      return .expiration role h.1 h.2
    none
  | _ => none

def check? (schema reason : String) (stmt : Advanced.Statement) : Option (Checked schema stmt) := do
  if h : StandaloneUtility.accepts schema then return ⟨h,← failure? reason stmt⟩
  none

def Checked.code (c : Checked schema stmt) : String :=
  match c.failure with
  | .stopList .. => "F0000"
  | .expiration .. => "22007"

def Checked.conditions (c : Checked schema stmt) : List String :=
  match c.failure with
  | .stopList .. => Objects.conditionsFor stmt
  | .expiration .. => EarlyUtility.conditions stmt ++
      ["The login role inventory is unchanged since initdb, with PostgreSQL 16.15 timestamp input rules."]

def Checked.json (c : Checked schema stmt) : Json :=
  let fields := match c.failure with
    | .stopList file .. => [("kind",toJson "missing-stop-list"),("file",toJson (file ++ ".stop"))]
    | .expiration role .. => [("kind",toJson "invalid-expiration"),("role",toJson role)]
  Json.mkObj (("sqlstate",toJson c.code) :: fields)

/-- The stock checker normalizes integer ACCEPT tokens before validating
the simple template. COPY and PARSER conflict only after both lookups.
Do not infer any other dictionary's initialization behavior here. -/
def searchOptions? (schema reason : String) (stmt : Advanced.Statement) :
    Option (Definitions.Decision (Objects.evaluate stmt)) := do
  guard (reason == "create_text_search.catalog" && StandaloneUtility.accepts schema)
  let .searchDefinition cmd := stmt | none
  match cmd.kind with
  | .dictionary => guard (cmd.options.any fun o => o.value.any (· matches .numeric _))
  | .configuration => guard (cmd.options.any (·.name == "copy") && cmd.options.any (·.name == "parser"))
  | _ => none
  let result ← Definitions.decide? (Objects.evaluate stmt)
  match result with
  | .accept row _ =>
    guard (row.kind == "dictionary" && row.detail == "simple" &&
      (row.initOptions == [("accept","0")] || row.initOptions == [("accept","1")]))
  | .reject code _ => guard (code == "22023" || code == "42601")
  return result

end SQLean.InitialCatalog.UtilityState
