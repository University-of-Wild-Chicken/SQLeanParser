import SQLean.ObjectPrerequisites
import SQLean.SessionGucContract.Spec

/-! Bind an explicit compact descriptor to the session inventory needed
by PostgreSQL's configuration commands. Supplied settings, legacy Boolean
certificates and independent utility errors take priority. -/
namespace SQLean.SessionPrerequisites
open Advanced SessionGucContract
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 session with effective roles, parameter privileges, setting entries and check hooks, current, reset, commit and rollback values.",
  "Importing a snapshot requires the transaction phase, whether a snapshot has been taken and the isolation level. A malformed identifier cannot import a snapshot. Transaction-local variables do not permit RESET. Earlier errors can determine the SQLSTATE."]

inductive Input where
  | values (arity : Nat)
  | current | reset | inspect | snapshot (identifier : String)
  deriving Repr, BEq

structure Plan where
  operation : String
  scope : GucScope
  names : List String
  input : Input
  deriving Repr, BEq

private def modeName (defaults : Bool) (m : TransactionMode) : String :=
  (if defaults then "default_transaction_" else "transaction_") ++ match m with
    | .readOnly _ => "read_only"
    | .deferrable _ => "deferrable"
    | .isolation _ => "isolation"

private def special (scope : GucScope) : GucSpecial → Plan
  | .schema _ => ⟨"SET",scope,["search_path"],.values 1⟩
  | .role _ => ⟨"SET",scope,["role"],.values 1⟩
  | .authorization name => ⟨"SET",scope,["session_authorization"],if name.isSome then .values 1 else .reset⟩
  | .xmlOption _ => ⟨"SET",scope,["xmloption"],.values 1⟩
  | .names enc => ⟨"SET",scope,["client_encoding"],if enc.isSome then .values 1 else .reset⟩
  | .timeZone zone => ⟨"SET",scope,["timezone"],match zone with
    | .localZone | .defaultZone => .reset
    | _ => .values 1⟩
  | .transaction defaults modes => ⟨"SET",scope,modes.map (modeName defaults),.values modes.length⟩
  | .snapshot token => ⟨"SET",scope,["transaction_isolation"],.snapshot token⟩
  | .catalog _ => ⟨"SET",scope,[],.values 1⟩

def describe : GucCommand → Plan
  | .show n => ⟨"SHOW",.implicit,[n],.inspect⟩
  | .showAll => ⟨"SHOW",.implicit,[],.inspect⟩
  | .reset n => ⟨"RESET",.implicit,[n],.reset⟩
  | .resetAll => ⟨"RESET",.implicit,[],.reset⟩
  | .readPath showValue path =>
    ⟨if showValue then "SHOW" else "RESET",.implicit,[String.intercalate "." path],
      if showValue then .inspect else .reset⟩
  | .set sc n v => ⟨"SET",sc,[n],if v.isSome then .values 1 else .reset⟩
  | .assign sc path input => ⟨"SET",sc,[String.intercalate "." path],match input with
    | .values xs => .values xs.length
    | .fromCurrent => .current
    | .defaultValue => .reset⟩
  | .special sc form => special sc form

structure Report (source : String) (cmd : GucCommand) where
  context : ObjectPrerequisites.Compact source
  plan : Plan
  bound : describe cmd = plan
  invalidSnapshot : Bool
  computed : snapshotDefect cmd = invalidSnapshot
  invalidReset : Bool
  resetChecked : resetDefect cmd = invalidReset

def inspect? (source : String) (cmd : GucCommand) : Option (Report source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl,_,rfl,_,rfl⟩

theorem Report.snapshot (r : Report source (.special scope (.snapshot token)))
    (bad : r.invalidSnapshot = true) (taken : Bool) (known : isolation ∈ isolationModes) :
    ∃ code, snapshotError scope token taken (some isolation) = some code :=
  snapshot_defect_rejected (r.computed.trans bad) taken known

theorem Report.excludes (r : Report source (.special scope (.snapshot token)))
    (bad : r.invalidSnapshot = true) (known : isolationDisplay s = some mode) (allowed : mode ∈ isolationModes) :
    ¬ Nonempty (Certificate s (.special scope (.snapshot token)) site) := by
  rintro ⟨cert⟩
  obtain ⟨_,failure⟩ := snapshot_transition_rejected (r.computed.trans bad) known allowed site
  rw [cert.step] at failure
  contradiction

theorem Report.reset_excludes (r : Report source (.reset n)) (bad : r.invalidReset = true) :
    ¬ Nonempty (Certificate s (.reset n) site) := by
  rintro ⟨cert⟩
  obtain ⟨_,failure⟩ := reset_transition_rejected (r.resetChecked.trans bad) s site
  rw [cert.step] at failure
  contradiction

private def scopeName : GucScope → String
  | .implicit => "implicit" | .session => "session" | .localScope => "localScope"

private def inputJson : Input → Json
  | .values n => Json.mkObj [("kind",toJson "values"),("arity",toJson n)]
  | .current => Json.mkObj [("kind",toJson "fromCurrent")]
  | .reset => Json.mkObj [("kind",toJson "reset")]
  | .inspect => Json.mkObj [("kind",toJson "inspect")]
  | .snapshot token => Json.mkObj [("kind",toJson "snapshot"),("identifier",toJson token)]

def Report.json (r : Report source cmd) : Json :=
  Json.mkObj [("kind",toJson "session-setting-prerequisites"),("stage",toJson "catalog-check"),
    ("obligations",toJson [Json.mkObj [("field",toJson "sessionSettings"),
      ("type",toJson "SessionGucContract.State")]]),("conditions",toJson conditions),
    ("status",toJson (if r.invalidSnapshot || r.invalidReset then "invalid" else "unsupported")),
    ("resolution",toJson (if r.invalidSnapshot then "snapshot-refutation" else
      if r.invalidReset then "reset-refutation" else "registration")),
    ("operation",toJson r.plan.operation),("scope",toJson (scopeName r.plan.scope)),
    ("settings",toJson r.plan.names),("input",inputJson r.plan.input)]

end SQLean.SessionPrerequisites
