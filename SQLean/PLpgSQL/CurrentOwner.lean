import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.RuntimeSQL
import SQLean.RoleContract.Json
import SQLean.DatabaseContract.Checker

/-! The dynamic database identifier is produced by format('%I', current_catalog).
An absent recipient and the current owner are decidable with the supplied role
inventory. A change to another role needs a privilege and ACL successor. -/
namespace SQLean.PLpgSQL.CurrentOwner
open Advanced DatabaseContract
open Lean (Json toJson)

def quote (n : Name) : String :=
  if RuntimeSQL.simpleIdentifier n &&
      (PostgresGrammar.Generated.keyword n).all (·.category == "UNRESERVED_KEYWORD") then n
  else "\"" ++ n.replace "\"" "\"\"" ++ "\""

def template (target : Name) := "ALTER DATABASE %I OWNER TO " ++ target
def generated (database target : Name) := "ALTER DATABASE " ++ quote database ++ " OWNER TO " ++ target

def target? (p : PLProgram) : Option Name := do
  let .executeSQL (.runtime (.call ["format"] [.literal (.text fmt),.contextValue .currentCatalog]))
      [] .discard .done := p | none
  let [_,role] := fmt.splitOn " OWNER TO " | none
  guard (fmt == template role && RuntimeSQL.simpleIdentifier role &&
    (PostgresGrammar.Generated.keyword role).isNone && role != "public")
  return role

def parse? (sql : String) : Option DatabaseDDL := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains ';' && !sql.contains '\u0000')
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .databaseDDL cmd ← (Advanced.parse sql).toOption | none
  return cmd

structure Open (p : PLProgram) where
  role : Name
  body : target? p = some role

def certify (p : PLProgram) : Option (Open p) :=
  match h : target? p with | some role => some ⟨role,h⟩ | none => none

structure Context where
  state : RoleContract.State
  configuration : RoleContract.Settings
  inventory : DatabaseInventory
  owner : Name
  config : state.roles.settings = some configuration
  source : configuration.databaseInfo = some inventory

def environment? (schema : String) : Option Context := do
  let doc ← (Json.parse schema).toOption
  let some sc ← (SchemaContract.decodeEnvironment schema).toOption | none
  let some rc ← (RoleContract.decode? schema).toOption | none
  guard (doc == Json.mkObj [("tables",.arr #[]), ("schemaState",RoleContract.schemaJson sc),
    ("roleCatalog",RoleContract.catalogJson rc)])
  let s : RoleContract.State := ⟨sc,rc⟩
  guard (s.wellFormed && (s.lookup sc.currentUser).isSome)
  match config : rc.settings with
  | none => none
  | some cfg =>
    match source : cfg.databaseInfo with
    | none => none
    | some db =>
      let entry ← DatabaseContract.lookup db db.current
      guard (db.wellFormed cfg.databases sc.roles && DDLContract.exactName db.current &&
        rc.memberships.all (·.databaseOwner == entry.owner))
      return ⟨s,cfg,db,entry.owner,config,source⟩

def Context.cmd (e : Context) (role : Name) : DatabaseDDL :=
  ⟨e.inventory.current,.owner (.named role)⟩

abbrev Proof (e : Context) (role : Name) :=
  DatabaseContract.Certificate (some e.state.schema) (some e.state.roles) (e.cmd role)

/-- The absent role excludes both the unchanged-owner and transfer rules
for this database, regardless of the actor's privileges. -/
theorem missingRole {s : RoleContract.State} {db : DatabaseInventory} {name role row}
    (bound : DatabaseContract.lookup db name = some row) (owner : row.owner ∈ s.schema.roles)
    (missing : role ∉ s.schema.roles) :
    ¬ DatabaseContract.Transition s actor cfg db ⟨name,.owner (.named role)⟩ after := by
  intro h
  cases h with
  | ownerNoop found same =>
    rw [bound] at found
    cases found
    change some role = some row.owner at same
    exact missing ((Option.some.inj same).symm ▸ owner)
  | owner _ found known =>
    change some role = some _ at found
    exact missing ((Option.some.inj found).symm ▸ known)

inductive Decision (e : Context) (role : Name) where
  | unchanged (same : role = e.owner) (cert : Proof e role) (effect : cert.output = e.state)
  | missing (row : DatabaseEntry) (found : DatabaseContract.lookup e.inventory e.inventory.current = some row)
      (owner : row.owner ∈ e.state.schema.roles) (absent : role ∉ e.state.schema.roles)

private theorem stateEq {s t : RoleContract.State} (sc : s.schema = t.schema) (rc : s.roles = t.roles) :
    s = t := by cases s; cases t; simp_all

private theorem ordinaryOwner {s t : RoleContract.State} {db db' : DatabaseInventory}
    (hs : s = t) (hd : db = db')
    (bad : ¬ DatabaseContract.Transition s actor cfg db ⟨name,.owner role⟩ after) :
    ¬ DatabaseContract.CheckedTransition t actor cfg db' site ⟨name,.owner role⟩ after := by
  cases hs
  cases hd
  intro h
  have raw : DatabaseContract.decodeCommand ⟨name,.owner role⟩ = .ok ⟨name,.owner role⟩ := rfl
  cases h with
  | ordinary decoded step =>
    rw [raw] at decoded
    cases decoded
    exact bad step
  | move decoded _ _ _ _ _ _ _ _ _ _ =>
    rw [raw] at decoded
    cases decoded

theorem Decision.missingExcludes {e : Context} {role : Name} {row : DatabaseEntry}
    (found : DatabaseContract.lookup e.inventory e.inventory.current = some row)
    (owner : row.owner ∈ e.state.schema.roles) (absent : role ∉ e.state.schema.roles) :
    ¬ Nonempty (Proof e role) := by
  rintro ⟨cert⟩
  have hs := stateEq (s := e.state) (t := cert.before)
    (Option.some.inj cert.declaredSchema) (Option.some.inj cert.declaredRoles)
  have cfg := Option.some.inj (e.config.symm.trans ((congrArg (fun st => st.roles.settings) hs).trans
    cert.declaredSettings))
  have hd := Option.some.inj (e.source.symm.trans ((congrArg (·.databaseInfo) cfg).trans
    cert.declaredInventory))
  exact ordinaryOwner hs hd (missingRole found owner absent) cert.step

structure Execution (p : PLProgram) (schema : String) where
  openBody : Open p
  env : Context
  supplied : environment? schema = some env
  parsed : parse? (generated env.inventory.current openBody.role) = some (env.cmd openBody.role)
  decision : Decision env openBody.role

def decide? (e : Context) (role : Name) : Option (Decision e role) := do
  if same : role = e.owner then
    let cert ← (DatabaseContract.check (some e.state.schema) (some e.state.roles) (e.cmd role)).toOption
    if effect : cert.output = e.state then return .unchanged same cert effect
    none
  else
    match found : DatabaseContract.lookup e.inventory e.inventory.current with
    | none => none
    | some row =>
      if owner : row.owner ∈ e.state.schema.roles then
        if absent : role ∉ e.state.schema.roles then return .missing row found owner absent
      none

def execute? (w : Open p) (schema : String) : Option (Execution p schema) := do
  match supplied : environment? schema with
  | none => none
  | some e =>
    if parsed : parse? (generated e.inventory.current w.role) = some (e.cmd w.role) then
      return ⟨w,e,supplied,parsed,← decide? e w.role⟩
    none

def conditions := [
  "The database, owner and role inventories are complete. PostgreSQL format and current_catalog resolve through pg_catalog with quote_all_identifiers off.",
  "The transaction permits DDL. No concurrent change or utility hook interferes with ownership checks."]

def Open.report (w : Open p) :=
  Json.mkObj [("kind","current-database-owner"),("stage","inline-execution"),("targetRole",toJson w.role),
    ("conditions",toJson conditions),("obligations",toJson [
      "Supply schemaState and roleCatalog with databaseInfo for current_catalog.",
      "The target role must be absent or already own the current database."])]

def Execution.fields (e : Execution p schema) : List (String × Json) :=
  [("dynamicDatabase",Json.mkObj [("stage","inline-execution"),("database",toJson e.env.inventory.current),
    ("owner",toJson e.env.owner),("targetRole",toJson e.openBody.role),
    ("sql",toJson (generated e.env.inventory.current e.openBody.role))])] ++
  match e.decision with | .unchanged .. => [("catalogUnchanged",toJson true)] | .missing .. => []

def Execution.issue (e : Execution p schema) : Option SelectContract.Diagnostic :=
  match e.decision with
  | .unchanged .. => none
  | .missing .. => some ⟨"postgresql.42704","The target database owner role does not exist"⟩

end SQLean.PLpgSQL.CurrentOwner
