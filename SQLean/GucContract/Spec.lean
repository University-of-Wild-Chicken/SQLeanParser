import SQLean.GucSyntax
import SQLean.SelectContract.Profile

/-! A standalone autocommit statement acts on three stock USERSET PostgreSQL
16 Boolean GUCs. RESET restores the supplied effective reset value for the
session, which may differ from the compiled-in boot value. -/
namespace SQLean.GucContract
open Advanced

def profileName := "sqlean-pg16-guc-v0.1"

private def messages := ["debug5","debug4","debug3","debug2","debug1","log","notice","warning","error"]

/-- Visible USERSET enums with ordinary SET behavior. The transaction
isolation settings have a separate state-dependent transition. -/
def stockEnums : List (String × List String) := [
  ("backslash_quote",["safe_encoding","on","off"]),
  ("bytea_output",["escape","hex"]), ("xmloption",["content","document"]),
  ("xmlbinary",["base64","hex"]), ("plan_cache_mode",["auto","force_generic_plan","force_custom_plan"]),
  ("stats_fetch_consistency",["none","cache","snapshot"]),
  ("password_encryption",["md5","scram-sha-256"]),
  ("client_min_messages",messages), ("icu_validation_level","disabled" :: messages),
  ("constraint_exclusion",["partition","on","off"]),
  ("debug_parallel_query",["off","on","regress"]),
  ("debug_logical_replication_streaming",["buffered","immediate"]),
  ("synchronous_commit",["local","remote_write","remote_apply","on","off"]),
  ("default_toast_compression",["pglz","lz4"]),
  ("intervalstyle",["postgres","postgres_verbose","sql_standard","iso_8601"])]

/-- Enum labels include aliases hidden by pg_settings. The display value
is canonical. A persistent SET validates the same spelling but stores
the literal instead of this display value. -/
def enumDisplay? (n : String) (values : List String) (v : String) : Option String := do
  if ["backslash_quote","constraint_exclusion","debug_parallel_query","compute_query_id",
      "synchronous_commit"].contains n then
    if ["true","yes","1"].contains v.toLower then return "on"
    if ["false","no","0"].contains v.toLower then return "off"
  if ["client_min_messages","icu_validation_level"].contains n then
    if v.toLower == "debug" then return "debug2"
    if v.toLower == "info" then return "info"
  values.find? (fun x => x.toLower == v.toLower)

def isolationModes := ["read uncommitted","read committed","repeatable read","serializable"]

/-- PostgreSQL 16.15 USERSET planner flags shared by the session and
persistent role setting rules. The three-key command profile stays separate. -/
def plannerSwitches := [
  "enable_async_append", "enable_gathermerge",
  "enable_bitmapscan", "enable_hashagg", "enable_hashjoin", "enable_incremental_sort",
  "enable_indexonlyscan", "enable_indexscan", "enable_material", "enable_memoize",
  "enable_mergejoin", "enable_nestloop", "enable_parallel_append", "enable_parallel_hash",
  "enable_partition_pruning", "enable_partitionwise_aggregate", "enable_partitionwise_join",
  "enable_presorted_aggregate", "enable_seqscan", "enable_sort", "enable_tidscan"]

/-- SQLSTATE emitted by PostgreSQL's gram.y action, before session lookup. -/
def actionError : GucCommand → Option String
  | .special _ (.catalog _) => some "0A000"
  | .special _ (.timeZone (.interval _ _ (some (a,b)) _)) =>
    if ![ZoneIntervalField.hour,.minute].contains a || b.any (· != .minute) then some "42601" else none
  | _ => none

private def customPart (n : String) := match n.toList with
  | [] => false
  | first :: rest => (first.isAlpha || first == '_' || first.toNat >= 128) &&
    rest.all (fun c => c.isAlphanum || c == '_' || c == '$' || c.toNat >= 128)

def customName (n : String) := let parts := n.splitOn "."; parts.length > 1 && parts.all customPart

inductive Key where
  | seqscan | indexscan | hashjoin
  deriving Repr, BEq, DecidableEq, Inhabited

def Key.name : Key → String
  | .seqscan => "enable_seqscan" | .indexscan => "enable_indexscan" | .hashjoin => "enable_hashjoin"

def Names (source : String) (k : Key) : Prop :=
  source.toList.all (fun c => c.toNat < 128) = true ∧ source.toLower = k.name

instance (n k) : Decidable (Names n k) := by unfold Names; infer_instance

structure Values where
  seqscan : Bool := true
  indexscan : Bool := true
  hashjoin : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

def Values.get (v : Values) : Key → Bool
  | .seqscan => v.seqscan | .indexscan => v.indexscan | .hashjoin => v.hashjoin

def Values.put (v : Values) (k : Key) (b : Bool) : Values :=
  match k with
  | .seqscan => {v with seqscan := b}
  | .indexscan => {v with indexscan := b}
  | .hashjoin => {v with hashjoin := b}

structure State where
  autocommit : Bool := true
  current : Values := {}
  reset : Values := {}
  deriving Repr, BEq, DecidableEq, Inhabited

def accepts (value : String) (b : Bool) : Bool :=
  value.toList.all (fun c => c.toNat < 128) &&
  (if b then ["1", "on", "t", "tr", "tru", "true", "y", "ye", "yes"]
   else ["0", "of", "off", "f", "fa", "fal", "fals", "false", "n", "no"]).contains value.toLower

inductive Value (reset : Bool) : Option String → Bool → Prop where
  | literal (accepted : accepts s b = true) : Value reset (some s) b
  | defaultValue : Value reset none reset

/-- SHOW has one non-null TEXT column bearing the canonical GUC name and the
server's on/off spelling. SET and RESET have empty descriptors and no rows. -/
inductive Transition (s : State) : GucCommand → State → Option (String × String) → String → Prop where
  | showValue (alone : s.autocommit = true) (key : Names name k) :
      Transition s (.show name) s (some (k.name, if s.current.get k then "on" else "off")) "SHOW"
  | reset (alone : s.autocommit = true) (key : Names name k) :
      Transition s (.reset name) {s with current := s.current.put k (s.reset.get k)} none "RESET"
  | set (alone : s.autocommit = true) (scope : mode ≠ .localScope) (key : Names name k)
      (accepted : Value (s.reset.get k) input b) :
      Transition s (.set mode name input) {s with current := s.current.put k b} none "SET"
  | localScope (alone : s.autocommit = true) (key : Names name k)
      (accepted : Value (s.reset.get k) input b) :
      Transition s (.set .localScope name input) s none "SET"

structure Certificate (before : State) (cmd : GucCommand) where
  after : State
  result : Option (String × String)
  tag : String
  step : Transition before cmd after result tag

def Certificate.output (c : Certificate before cmd) : List SelectContract.OutputColumn :=
  c.result.toList.map fun pair => ⟨pair.1, ⟨.text, false⟩, some .databaseDefault⟩

end SQLean.GucContract
