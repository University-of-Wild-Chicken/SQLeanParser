import SQLean.RoleContract.Session
import SQLean.ObjectDropContract.Spec
import SQLean.RoutineDropContract.Checker

namespace SQLean.ObjectDropContract
open Advanced SelectContract
open Lean (fromJson? toJson FromJson ToJson)
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let fields ← (← Lean.Json.parse source).getObj?
  let shared := fields.get? "removalState"
  if shared.isSome && (fields.contains "objectDropState" || fields.contains "routineDropState") then
    throw "Choose one shared or statement-specific DROP inventory"
  let some obj := shared <|> fields.get? "objectDropState" | return none
  let mut normalized := obj
  if shared.isSome then
    if (← obj.getObj?).contains "closedNames" then throw "Shared names belong under graph.names.owners"
    let owners ← (← (← obj.getObjVal? "graph").getObjVal? "names").getObjVal? "owners"
    normalized := normalized.setObjVal! "closedNames" (← owners.getObjVal? "closedNames")
  for (key,value) in [("inTransactionBlock", Lean.Json.null),("databaseEncoding",.null),("collationEncodings",.arr #[])] do
    unless (← normalized.getObj?).contains key do normalized := normalized.setObjVal! key value
  let s ← fromJson? normalized
  unless toJson (s : State) == normalized do throw "Unexpected objectDropState fields"
  return some s

/-- Routine drops can use the same graph, names and ownership ledger.
The legacy routine-only format keeps its all-visible-signatures premise. -/
def decodeRoutine (source : String) : Except String (Option RoutineDropContract.State) := do
  if (← (← Lean.Json.parse source).getObj?).contains "removalState" then
    let some st ← decode source | throw "Missing shared DROP inventory"
    unless legal st do throw "Inconsistent shared DROP inventory"
    return some st.graph
  RoutineDropContract.decode source

/-- A session can establish the transaction-block error without any
object inventory. Refuse to infer writability when the setting is absent.
Read-only errors have priority in ProcessUtility. -/
structure BlockedIndex (settings : SessionGucContract.State) (cmd : ObjectRemoval) where
  count : Nat
  index : concurrent? cmd = some (.index,count)
  active : settings.phase = "active"
  observed : settings.entries.any (fun e => e.name.toLower == "transaction_read_only") = true
  writable : (RoleContract.Session.project? settings none).any (fun f => !f.readOnly) = true

theorem BlockedIndex.excludes (b : BlockedIndex settings cmd) {s : State}
    (same : s.inTransactionBlock = some true) :
    ¬ Nonempty (Certificate (some s) cmd) :=
  noCertificate (concurrent_blocked same b.index)

def blockedIndex? (settings : SessionGucContract.State) (cmd : ObjectRemoval) :
    Option (BlockedIndex settings cmd) := do
  match index : concurrent? cmd with
  | some (.index,n) =>
    if active : settings.phase = "active" then
      if observed : settings.entries.any (fun e => e.name.toLower == "transaction_read_only") then
        if writable : (RoleContract.Session.project? settings none).any (fun f => !f.readOnly) then
          return ⟨n,index,active,observed,writable⟩
    none
  | _ => none

def blockError : Diagnostic :=
  ⟨"postgresql.25001","DROP INDEX CONCURRENTLY cannot run inside a transaction block"⟩

def conditions := [
  "PostgreSQL 16.15 with stable object identities, search path, roles and complete dependency edges.",
  "The mode and ownership checks exclude success without predicting the first SQLSTATE."]

private def targetSummary : ObjectRemovalTargets → String × Nat
  | .relations _ _ names => ("pg_class",names.length)
  | .types _ names => ("pg_type",names.length)
  | .extensions names => ("pg_extension",names.length)
  | .named k names => (SecurityLabelContract.catalogOf k,names.length)
  | .attached k .. => ((match k with
    | .rule => "pg_rewrite" | .trigger => "pg_trigger" | .policy => "pg_policy"),1)

def requirements (cmd : ObjectRemoval) : Lean.Json :=
  let (catalog, count) := targetSummary cmd.targets
  let resolution := if modeConflict cmd then "concurrent-mode"
    else if arrayRoot cmd then "array-ownership" else "lookup"
  Lean.Json.mkObj [
    ("kind",toJson "object-drop-prerequisites"), ("stage",toJson "catalog-check"),
    ("resolution",toJson resolution), ("status",toJson (if blocked cmd then "invalid" else "unsupported")),
    ("catalog",toJson catalog), ("targetCount",toJson count),
    ("ifExists",toJson cmd.ifExists), ("cascade",toJson cmd.cascade),
    ("requiresTopLevel",toJson (concurrent? cmd).isSome), ("conditions",toJson conditions),
    ("obligations",Lean.Json.arr #[Lean.Json.mkObj [("field",toJson "objectDropState"),
      ("type",toJson "ObjectDropContract.State")]])]

def check (snapshot : Option State) (cmd : ObjectRemoval) (fuel := 1024)
    (explicitSnapshot : Bool := true) : Except Failure (Certificate snapshot cmd) := do
  if fuel == 0 then throw exhausted
  match supplied : snapshot with
  | none =>
    if explicitSnapshot then
      if h : blocked cmd then
        have _blocked := no_certificate_of_blocked h
        throw (invalid "object_drop.impossible" "Concurrent DROP restrictions or array ownership preclude deletion")
    throw (unsupported "object_drop.catalog" "Supply closed object names, identities, ownership and pg_depend edges")
  | some s =>
    if input : legal s then
      match step : transition s cmd with
      | .ok out =>
        if post : legal out.after then return ⟨s,supplied,input,out,step,post⟩
        throw (unsupported "object_drop.successor" "The remaining metadata requires an additional catalog transition")
      | .error (.sql code) =>
        have _blocked := noCertificate step
        throw (invalid ("postgresql." ++ code) "PostgreSQL object lookup, ownership or deletion precondition failed")
      | .error .outside => throw (unsupported "object_drop.catalog" "The name, type or dependency observation is incomplete")
    throw (invalid "object_drop.catalog" "Inconsistent object drop inventory")

end SQLean.ObjectDropContract
