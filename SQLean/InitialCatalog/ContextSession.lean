import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Replication
import SQLean.InitialCatalog.Settings
import SQLean.PLpgSQL.Spec
import SQLean.SessionGucContract.Checker

/-! Stock-only refinements of unresolved replication, installation and
session obligations. The caller retains the original catalog requirements
and gives an explicit inventory or an earlier decision precedence. -/
namespace SQLean.InitialCatalog.ContextSession
open Advanced
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .replicationDDL (.subscriptionOptions ..) | .replicationDDL (.publicationCreate ..)
  | .extensionDDL ⟨_,.create true _⟩ | .doBlock _ | .guc (.show _) | .guc (.reset _) => true
  | _ => false

/-- The protected command must actually raise invalid_parameter_value.
A handler with a different condition, another statement or a nonempty
action cannot use the rollback-only result. -/
structure Caught (body : PLProgram) where
  cmd : GucCommand
  shape : body = .handled [] (.sqlStatement (.setting cmd) .done)
    (.last [.named "invalid_parameter_value"] .done) .done
  known : PLpgSQL.ioSetting cmd = true
  initial : SessionGucContract.State
  stock : settings cmd = some initial
  legal : SessionGucContract.legal {initial with phase := "active"} = true
  failure : SessionGucContract.transition {initial with phase := "active"} cmd = .error (.sql "22023")

theorem Caught.no_success (h : Caught body) (out : SessionGucContract.Output) :
    SessionGucContract.transition {h.initial with phase := "active"} h.cmd ≠ .ok out := by
  rw [h.failure]
  intro impossible
  cases impossible

def caught? (body : PLProgram) : Option (Caught body) :=
  match body with
  | .handled [] (.sqlStatement (.setting cmd) .done)
      (.last [.named "invalid_parameter_value"] .done) .done =>
    if hk : PLpgSQL.ioSetting cmd = true then
      match hs : settings cmd with
      | some s =>
        let active := {s with phase := "active"}
        if hw : SessionGucContract.legal active = true then
          match h : SessionGucContract.transition active cmd with
          | .error (.sql "22023") => some ⟨cmd,rfl,hk,s,hs,hw,h⟩
          | _ => none
        else none
      | none => none
    else none
  | _ => none

inductive Outcome where
  | subscription (binary : Bool)
  | publication
  | installed
  | handled (entry : SessionGucContract.Entry)
  | session (entry : SessionGucContract.Entry) (output : SessionGucContract.Output)

/-- Keep the database qualifier in the relation lookup. Only the current
database's empty public schema licenses this missing-table inference. The
integer option is decoded as an ICONST, including nondecimal spellings. -/
private def replication? (cmd : ReplicationDDL) : Option Outcome := do
  let s := Replication.fresh
  guard (ReplicationContract.wellFormed s)
  match cmd with
  | .subscriptionOptions n [o] =>
    guard (ReplicationContract.nameOK n && o.name == "binary" && o.integer && o.value.isSome)
    let b ← ReplicationContract.Declaration.boolean o
    let .error (.invalid "42704") := ReplicationContract.transition s cmd | none
    return .subscription b
  | .publicationCreate n false [.table target [] none] [] =>
    guard (ReplicationContract.nameOK n && ReplicationContract.nameOK target.name &&
      target.database == some s.database && target.schema == some "public")
    let .error (.invalid "42P01") := ReplicationContract.transition s cmd | none
    return .publication
  | _ => none

/-- One extra USERSET entry beside the stock identity projection. The
optional trace_sort switch requires a build that registers it. Neither
projection closes any other missing setting or supports SHOW ALL. -/
private def userEntry (name vartype display : String) : SessionGucContract.Entry :=
  let image : SessionGucContract.Value := ⟨display,false⟩
  { name, context := "user", vartype, min := 0, max := 0, unit := "", enums := []
    listInput := false, listQuote := false, showAll := true, resetAll := true
    readRestricted := false, description := none
    current := image, onCommit := image, onRollback := image, reset := image }

private def session? (cmd : GucCommand) : Option Outcome := do
  let e ← match cmd with
    | .reset n => do
      guard (RoleContract.appName n && ParameterNames.registered? n == some true)
      pure (userEntry "application_name" "string" "")
    | .show n => do
      guard (n.toLower == "trace_sort" && RoleContract.booleanName n)
      pure (userEntry "trace_sort" "bool" "off")
    | _ => none
  let base ← settings (.show "role")
  let s := {base with entries := e :: base.entries}
  let c ← (SessionGucContract.check s cmd).toOption
  guard (c.output.state == s && c.output.warnings.isEmpty)
  return .session e c.output

def derive? (reason : String) (stmt : Advanced.Statement) : Option Outcome := do
  match reason,stmt with
  | "replication.catalog",.replicationDDL cmd => replication? cmd
  | "extension.catalog",.extensionDDL ⟨"plpgsql",.create true []⟩ =>
    let .ok (.extension []) ← Administration.evaluate stmt | none
    return .installed
  | "guc.catalog",.doBlock body =>
    let h ← caught? body
    let e ← h.initial.entries.find? (·.name == "effective_io_concurrency")
    return .handled e
  | "guc_name",.guc cmd => session? cmd
  | _,_ => none

structure Certificate (reason : String) (stmt : Advanced.Statement) where
  outcome : Outcome
  derived : derive? reason stmt = some outcome

def check? (reason : String) (stmt : Advanced.Statement) : Option (Certificate reason stmt) :=
  match h : derive? reason stmt with
  | some out => some ⟨out,h⟩
  | none => none

theorem unique (a b : Certificate reason stmt) : a.outcome = b.outcome :=
  Option.some.inj (a.derived.symm.trans b.derived)

def Certificate.profile (c : Certificate reason stmt) : String :=
  match c.outcome with
  | .subscription _ | .publication => ReplicationContract.profileName
  | .installed => Administration.profileName
  | .handled _ => PLpgSQL.profileName
  | .session .. => SessionGucContract.profileName

def Certificate.conditions (c : Certificate reason stmt) : List String :=
  match c.outcome with
  | .subscription _ | .publication => replicationConditions
  | .installed => Administration.conditionsFor stmt
  | .handled _ => settingsConditions ++
      ["The PL/pgSQL block enters an active transaction with stock effective_io_concurrency (1, range 0 through 1000). The only handler catches SQLSTATE 22023 and its subtransaction rolls back before the empty action."]
  | .session e _ => settingsConditions ++
      if e.name == "trace_sort" then
        ["The PostgreSQL build registers trace_sort as a visible USERSET Boolean, currently off."]
      else ["The client supplies no startup application name. The current and reset application_name are empty."]

def Outcome.rule : Outcome → String
  | .subscription _ => "subscription-lookup"
  | .publication => "publication-table"
  | .installed => "installed-extension"
  | .handled _ => "io-handler"
  | .session e _ => if e.name == "trace_sort" then "trace-sort" else "application-reset"

def Outcome.sqlstate : Outcome → Option String
  | .subscription _ => some "42704"
  | .publication => some "42P01"
  | _ => none

def Certificate.issue (c : Certificate reason stmt) : Option SelectContract.Diagnostic :=
  c.outcome.sqlstate.map fun code => ⟨"postgresql." ++ code,
    if code == "42704" then "The subscription does not exist in the current database"
    else "The publication table does not exist in the current database"⟩

def Certificate.unchanged (c : Certificate reason stmt) : Bool := c.issue.isNone

private def settingFields (e : SessionGucContract.Entry) : List (String × Json) :=
  [("setting",toJson e.name),("before",toJson e.current.display),("current",toJson e.current.display)]

def Certificate.fields (c : Certificate reason stmt) : List (String × Lean.Json) :=
  let info := [("rule",toJson c.outcome.rule),("sqlstate",toJson c.outcome.sqlstate)]
  let detail := match c.outcome with
    | .handled e => settingFields e ++ [("caught",toJson true),("handledSqlstate",toJson "22023"),
        ("onCommit",toJson e.onCommit.display),("onRollback",toJson e.onRollback.display)]
    | .session e _ => settingFields e
    | _ => []
  ("contextSession",Json.mkObj (info ++ detail)) :: match c.outcome with
    | .installed => [("initialAdministration",Json.mkObj [("extension",Json.mkObj [("installed",.arr #[])])])]
    | .handled _ => [("stage",toJson "plpgsql-first-use")]
    | .session _ out => [("commandTag",toJson out.tag),("resultRows",toJson out.rows)]
    | _ => []

end SQLean.InitialCatalog.ContextSession
