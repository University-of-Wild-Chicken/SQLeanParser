import SQLean.StoredTarget.Spec
import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.Relations
import SQLean.SchemaJson

namespace SQLean.StoredTarget
open Advanced SelectContract IndexContract
open Lean (Json toJson)

/-- Normalizing concurrent builds and custom integer classes may replace
method and opclass choices. The target and column names are invariant. -/
theorem normalized_issue (ts : Catalog) (cmd : CreateIndex) (cls) :
    plainIssue ts (Lookup.columnRequest cmd cls) = plainIssue ts cmd := by
  cases cls <;> simp [plainIssue,Lookup.columnRequest,Function.comp_def] <;> rfl

theorem admission_exclusion (bad : plainIssue ts cmd = some why) (p st names facts tx) :
    ¬ Nonempty (Lookup.Admission p ts st names facts tx cmd) := by
  rintro ⟨a⟩
  have h := (normalized_issue ts cmd a.resolved).trans bad
  exact plain_exclusion h p (some st) ⟨a.definition⟩

def conditions := [
  "The supplied tables and named key indexes form a closed snapshot of standalone user tables. Table names, unqualified visibility and all user columns are complete. No other indexable relation, materialized view or temporary object supplies the target.",
  "This rules out successful definition or a guarded skip on that snapshot. The first PostgreSQL error may depend on schema lookup, privileges, other options or transaction phase."]

def Issue.code : Issue → String
  | .table => "stored.missing_table"
  | .key _ => "stored.missing_key"
  | .includeColumn _ => "stored.missing_include"

def Issue.message : Issue → String
  | .table => "No target table is present in the closed table inventory."
  | .key n => s!"The supplied target table has no key column '{n}'."
  | .includeColumn n => s!"The supplied target table has no INCLUDE column '{n}'."

def target : Advanced.Statement → Option (Option Name × Option Name × Name)
  | .createIndex c => some (none,c.schema,c.table)
  | stmt => StoredItems.source stmt

/-- A different schema, a hidden table, a possible constraint index or
a built-in name may require additional relation metadata. -/
def eligible (ts : Catalog) (stmt : Advanced.Statement) (why : Issue) : Bool := Id.run do
  let some (none,sc,n) := target stmt | return false
  unless DDLContract.exactName n && !InitialCatalog.relationNames.contains n &&
    !n.startsWith "pg_" && sc.all (fun s => DDLContract.exactName s &&
      !s.startsWith "pg_" && s != "information_schema") do return false
  match why with
  | .table => return DDLContract.namespaceAvailable ts n
  | .key col | .includeColumn col => return DDLContract.userColumn col

def block? (ts : Catalog) : (stmt : Advanced.Statement) → Option {why // Obstruction ts stmt why}
  | .createIndex c =>
    match h : plainIssue ts c with
    | some why => some ⟨why,.plain h⟩
    | none => none
  | .indexDefinition c =>
    if h : expressionMissing ts c then some ⟨.table,.expression h⟩ else none
  | .statistics c =>
    if h : statisticsMissing ts c then some ⟨.table,.statistics h⟩ else none
  | _ => none

structure Certificate (stmt : Advanced.Statement) where
  tables : Catalog
  environment : EnvironmentEvidence .basicV37 tables []
  isolated : DDLContract.isolatedTables tables = true
  why : Issue
  scope : eligible tables stmt why = true
  blocked : Obstruction tables stmt why

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate stmt) := do
  guard (Lookup.compact schema)
  let ts ← (Advanced.decodeCatalogJson schema).toOption
  let .ok env := checkEnvironment .basicV37 ts [] | none
  if isolated : DDLContract.isolatedTables ts then
    let bad ← block? ts stmt
    if covered : eligible ts stmt bad.val then
      return ⟨ts,env.down,isolated,bad.val,covered,bad.property⟩
    none
  else none

def Certificate.report {stmt} (c : Certificate stmt) : Json :=
  let previous := match stmt with
    | .createIndex cmd => Lookup.report cmd
    | _ => StoredItems.report stmt (some c.why.code)
  let (_,ns,n) := (target stmt).getD (none,none,"")
  let missing : Option Name := match c.why with
    | .table => none
    | .key col | .includeColumn col => some col
  let details : List (String × Json) := [
    ("conditions",toJson conditions),("resolution","closed-tables"),
    ("obstruction",toJson c.why.code),("status","invalid"),
    ("table",toJson n),("schema",toJson ns),("missingColumn",toJson missing),
    ("obligations",Json.arr #[])]
  details.foldl (fun obj field => obj.setObjVal! field.1 field.2) previous

end SQLean.StoredTarget
