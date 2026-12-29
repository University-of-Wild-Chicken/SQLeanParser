import SQLean.InitialCatalog.StandaloneUtility

/-! Conditional database creation, locale installation and session settings
in a PostgreSQL 16.15 bootstrap cluster. Each command starts independently.
A compact table list supplies no facts about a running cluster or session. -/
namespace SQLean.InitialCatalog.LocaleAnalysis
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-stock-locale-analysis-v0.1"

def conditions : List String := settingsConditions ++ [
  "Database postgres, empty public schema, default search path and no temporary namespace or event triggers. Only postgres, template0 and template1 exist. CREATE DATABASE runs at top level outside transaction blocks.",
  "Both pristine UTF8 libc C templates are idle, copyable in pg_default, with sufficient storage. No concurrent changes, nonstandard hooks or extensions besides plpgsql.",
  "Stock C and POSIX collations. ICU provider spelling and version match the pinned PostgreSQL 16.15 host observations."]

def relevant : Advanced.Statement → Bool
  | .databaseDDL _ | .createCollation _ | .guc _ => true
  | _ => false

inductive Request where
  | database (cmd : DatabaseDDL)
  | collation (cmd : CreateCollation)
  | session (cmd : GucCommand)

def project? (reason : String) (stmt : Advanced.Statement) : Option Request :=
  match reason,stmt with
  | "database.inventory",.databaseDDL c => some (.database c)
  | "create_collation.catalog",.createCollation c => some (.collation c)
  | "guc_catalog",.guc c => some (.session c)
  | _,_ => none

inductive Result where
  | failure (stage state : String)
  | database (name owner source : Name) (layout : DatabaseLayout) (template allow : Bool) (limit : Int)
  | collation (row : CollationDefinitionContract.Row)
  | setting (name before after : String) (showValue : Bool)
  deriving Repr, BEq

private def databaseScalar : DatabaseOption → Bool
  | .connectionLimit _ => true
  | .argument "connection_limit" (.numeric raw) => raw.contains '.'
  | .argument key v => ["allow_connections","is_template"].contains key && match v with
    | .numeric n => n.toInt?.any (fun i => toString i == n)
    | .text s => ["0","1","true","false","on","off"].contains s.toLower
    | _ => false
  | _ => false

/-- Removing explicit C locale fields is safe only for a pristine libc C
template. Keep the original encoding argument for the server-encoding
and template0 checks in Administration. -/
private def templateOptions? (opts : List DatabaseOption) : Option (List DatabaseOption) := do
  guard (decide (opts.map DatabaseContract.optionName).Nodup)
  let reduced := opts.filter fun o => !(o matches .argument "lc_collate" (.text "C")
    | .argument "lc_ctype" (.text "C"))
  guard (reduced.length < opts.length && reduced.length == 2 && reduced.contains (.template "template0")
    && reduced.any (· matches .argument "encoding" (.text _)))
  return reduced

private def database? (cmd : DatabaseDDL) : Option Result := do
  let .create opts := cmd.edit | none
  guard (TableNamespace.idOK cmd.name && !["postgres","template0","template1"].contains cmd.name)
  let normalized ← if opts.length == 1 && opts.all databaseScalar then some opts else templateOptions? opts
  let decoded := DatabaseContract.decodeCommand ⟨cmd.name,.create normalized⟩
  match decoded with
  | .error state => return .failure "database-option" state
  | .ok c =>
    match ← Administration.evaluate (.databaseDDL c) with
    | .error state => return .failure "database-template" state
    | .ok (.database n owner layout template allow limit) =>
      guard (layout.provider == "c" && layout.collate == "C" && layout.ctype == "C")
      return .database n owner (DatabaseContract.templateName normalized) layout template allow limit
    | _ => none

private def portable (oid : Nat) (n : Name) : CollationDefinitionContract.Row :=
  ⟨oid,"pg_catalog",n,"sqlean_test",⟨"c",true,none,some n,some n,none,none,none⟩⟩

private def observed (s : String) : CollationDefinitionContract.ProviderFact :=
  ⟨"i",none,none,some s,none,some s,some "153.121",true,none⟩

/-- The source closure is local to the namespaces the command probes.
In particular the target need only be absent in public. A pg_catalog
collation with the same spelling does not block that insertion. -/
private def source? (c : CreateCollation) : Option (List Name) := do
  let path ← match c.source with
    | .copy p => some p
    | .options [o] => if o.name == "from" then (BaseTypeContract.qnames o).toOption else some []
    | .options _ => some []
  guard (path.all TableNamespace.idOK)
  match path with
  | [] => return []
  | [n] | ["pg_catalog",n] =>
    guard (["C","POSIX"].contains n || !collationNames.contains n)
    return [n]
  | ["public",n] | ["information_schema",n] => return [n]
  | _ => none

private def collation? (c : CreateCollation) : Option Result := do
  guard (c.name.all TableNamespace.idOK)
  let n ← match c.name with
    | [n] | ["public",n] => some n
    | [s,n] => if unknownSchema s then some n else none
    | _ => none
  let sources ← source? c
  let state : CollationDefinitionContract.State :=
    ⟨⟨"postgres","sqlean_test",true,schemas,schemas,["public"],["pg_catalog","public"],some "public"⟩,
      "UTF8",(n :: sources).eraseDups,[portable 950 "C",portable 951 "POSIX"],
      [observed "C",observed "und-u-ks-level3"],[16384]⟩
  match CollationDefinitionContract.check (some state) c 1024 with
  | .error (.invalid e) =>
    guard (e.code.startsWith "postgresql.")
    return .failure "collation" (e.code.dropPrefix "postgresql.").toString
  | .ok cert =>
    let row ← cert.after.rows.find? (·.schema == "public")
    return .collation row
  | _ => none

/-- Exact integral hexadecimal inputs without signs, exponents or units.
After base conversion the ordinary session checker decides range, access,
transactional state and the PostgreSQL display unit. -/
def hexKB? (raw : String) : Option Nat := do
  guard (raw.startsWith "0x" || raw.startsWith "0X")
  let ds := (raw.drop 2).toString.toList
  guard (!ds.isEmpty && ds.length ≤ 8)
  let mut total := 0
  for c in ds do
    let some digit := "0123456789abcdef".toList.idxOf? c.toLower | none
    total := 16 * total + digit
  guard (total ≤ 2147483647)
  return total

private def session? (cmd : GucCommand) : Option Result := do
  let (name,normalized) ← match cmd with
    | .assign scope ["work_mem"] (.values [.text raw]) => do
      guard (scope == .implicit || scope == .session)
      let amount ← hexKB? raw
      pure ("work_mem",GucCommand.assign scope ["work_mem"] (.values [.text (toString amount)]))
    | .readPath true ["plpgsql","extra_errors"] => some ("plpgsql.extra_errors",cmd)
    | _ => none
  let s ← settings cmd
  let before ← s.entries.find? (·.name == name)
  match SessionGucContract.check s normalized 1024 .bootstrap with
  | .error (.invalid e) =>
    guard (e.code.startsWith "postgresql.")
    return .failure "session-input" (e.code.dropPrefix "postgresql.").toString
  | .ok c =>
    let after ← c.output.state.entries.find? (·.name == name)
    let showValue := c.output.tag == "SHOW"
    guard (c.output.warnings.isEmpty && (if showValue then
      c.output.rows == [[some after.current.display]] && c.output.columns == [(name,false)]
      else c.output.tag == "SET" && c.output.rows.isEmpty && c.output.columns.isEmpty))
    return .setting name before.current.display after.current.display showValue
  | _ => none

def Request.run? : Request → Option Result
  | .database c => database? c
  | .collation c => collation? c
  | .session c => session? c

def Valid (reason : String) (stmt : Advanced.Statement) (r : Result) : Prop :=
  ∃ req, project? reason stmt = some req ∧ req.run? = some r

def check? (reason : String) (stmt : Advanced.Statement) : Option Result :=
  (project? reason stmt).bind Request.run?

theorem checked_iff : check? reason stmt = some r ↔ Valid reason stmt r := by
  simp [check?,Valid,Option.bind_eq_some_iff]

theorem Valid.unique {a b : Result} (ha : Valid reason stmt a) (hb : Valid reason stmt b) : a = b :=
  Option.some.inj ((checked_iff.mpr ha).symm.trans (checked_iff.mpr hb))

def Result.issue : Result → Option SelectContract.Diagnostic
  | .failure stage state => some ⟨"postgresql." ++ state,"PostgreSQL rejects the command during " ++ stage⟩
  | _ => none

def Result.unchanged : Result → Bool
  | .setting .. => true
  | _ => false

def Result.columns : Result → List Json
  | .setting n _ _ true => [Json.mkObj [("name",toJson n),("nullable",toJson false),("type",toJson "text")]]
  | _ => []

def Result.collations : Result → List (Option String)
  | .setting _ _ _ true => [some "default"]
  | _ => []

theorem Result.descriptor (r : Result) : r.columns.length = r.collations.length := by
  cases r with
  | setting _ _ _ showValue => cases showValue <;> rfl
  | _ => rfl

def Result.fields : Result → List (String × Json)
  | .failure .. => []
  | .database .. => [("catalogUnchanged",toJson false),("commandTag",toJson "CREATE DATABASE")]
  | .collation .. => [("catalogUnchanged",toJson false),("commandTag",toJson "CREATE COLLATION")]
  | .setting _ _ value true => [("commandTag",toJson "SHOW"),("resultRows",toJson [[value]])]
  | .setting _ _ _ false => [("commandTag",toJson "SET")]

def Result.json : Result → Json
  | .failure stage state => Json.mkObj [("rule",toJson stage),("sqlstate",toJson state)]
  | .database n owner source layout template allow limit =>
    Json.mkObj [("rule",toJson "database"),("name",toJson n),("owner",toJson owner),
      ("template",toJson source),("encoding",toJson layout.encoding),("provider",toJson layout.provider),
      ("collate",toJson layout.collate),("ctype",toJson layout.ctype),("tablespace",toJson layout.tablespace),
      ("isTemplate",toJson template),("allowConnections",toJson allow),("connectionLimit",toJson limit)]
  | .collation row => Json.mkObj [("rule",toJson "collation"),("name",toJson row.name),
      ("schema",toJson row.schema),("owner",toJson row.owner),("locale",toJson row.locale)]
  | .setting name prior current showValue =>
    Json.mkObj [("rule",toJson (if showValue then "show" else "set-memory")),("name",toJson name),
      ("before",toJson prior),("after",toJson current)]

end SQLean.InitialCatalog.LocaleAnalysis
