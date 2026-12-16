import SQLean.PrivilegeContract.Spec
import SQLean.TransactionControl.Spec

/-! Static eligibility for PostgreSQL 16 maintenance. The result records the
requested work, including repeated targets, without predicting page changes,
statistics estimates or the number of rows sampled. -/
namespace SQLean.MaintenanceContract
open Advanced
abbrev Phase := TransactionControlContract.Phase

def profileName := "sqlean-pg16-vacuum-analyze-v0.1"

inductive OptionError where
  | syntax | value | combination | unregistered
  deriving Repr, BEq, DecidableEq

structure Settings where
  verbose : Bool := false
  skipLocked : Bool := false
  analyze : Bool := false
  freeze : Bool := false
  full : Bool := false
  disableSkipping : Bool := false
  processMain : Bool := true
  processToast : Bool := true
  indexCleanup : Option (Option Bool) := none
  truncate : Option Bool := none
  parallel : Option Nat := none
  bufferKB : Option Nat := none
  skipStats : Bool := false
  onlyStats : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def boolean : MaintenanceValue → Except OptionError Bool
  | .omitted | .integer 1 => .ok true
  | .integer 0 => .ok false
  | .text s =>
    if ["true","on"].contains s.toLower then .ok true
    else if ["false","off"].contains s.toLower then .ok false else .error .syntax
  | .numeric raw =>
    -- defGetBoolean accepts the integer nodes 0 and 1. A decimal
    -- forms a Float node, even when its mathematical value is 0 or 1.
    match raw.splitOn "." with
    | [a,b] =>
      if !a.isEmpty && !b.isEmpty && a.toList.all Char.isDigit && b.toList.all Char.isDigit
      then .error .syntax else .error .unregistered
    | _ => .error .unregistered
  | _ => .error .syntax

/-- The decimal kB, MB and GB subset of the PostgreSQL GUC size reader. -/
def bufferKB (val : MaintenanceValue) : Except OptionError Nat := do
  let n ← match val with
    | .integer i => if i < 0 then throw .value else pure i.toNat
    | .text s => do
      let units := [("kB",1),("MB",1024),("GB",1048576)]
      let (suffix,factor) := (units.find? (fun pair => s.endsWith pair.1)).getD ("",1)
      let digits := (s.dropEnd suffix.length).toString
      unless !digits.isEmpty && digits.toList.all Char.isDigit do throw .unregistered
      -- Other PostgreSQL integer syntaxes include octal and hexadecimal.
      if digits.length > 1 && digits.startsWith "0" then throw .unregistered
      let some n := digits.toNat? | throw .unregistered
      pure (n*factor)
    | .omitted => throw .syntax
    | .numeric _ => throw .unregistered
  if n != 0 && (n < 128 || n > 16777216) then throw .value
  return n

def option (vacuum : Bool) (s : Settings) (o : MaintenanceOption) : Except OptionError Settings := do
  match o.name with
  | "verbose" => return {s with verbose := ← boolean o.value}
  | "skip_locked" => return {s with skipLocked := ← boolean o.value}
  | "buffer_usage_limit" => return {s with bufferKB := some (← bufferKB o.value)}
  | n =>
    unless vacuum do throw .syntax
    match n with
    | "analyze" => return {s with analyze := ← boolean o.value}
    | "freeze" => return {s with freeze := ← boolean o.value}
    | "full" => return {s with full := ← boolean o.value}
    | "disable_page_skipping" => return {s with disableSkipping := ← boolean o.value}
    | "process_main" => return {s with processMain := ← boolean o.value}
    | "process_toast" => return {s with processToast := ← boolean o.value}
    | "skip_database_stats" => return {s with skipStats := ← boolean o.value}
    | "only_database_stats" => return {s with onlyStats := ← boolean o.value}
    | "truncate" => return {s with truncate := some (← boolean o.value)}
    | "index_cleanup" =>
      if o.value == .omitted || (match o.value with | .text v => v.toLower == "auto" | _ => false) then
        return {s with indexCleanup := some none}
      return {s with indexCleanup := some (some (← boolean o.value))}
    | "parallel" =>
      match o.value with
      | .integer i => if 0 ≤ i && i ≤ 1024 then return {s with parallel := some i.toNat} else throw .syntax
      | .numeric _ => throw .unregistered
      | _ => throw .syntax
    | _ => throw .syntax

def interpret (m : Maintenance) : Except OptionError Settings := do
  let s ← m.options.foldlM (option m.vacuum) {analyze := !m.vacuum}
  if s.full && ((s.parallel.getD 0 > 0) || (s.bufferKB.isSome && !s.analyze) ||
      s.disableSkipping || !s.processToast) then throw .combination
  if !s.analyze && m.targets.any (!·.columns.isEmpty) then throw .combination
  if s.onlyStats && (!m.targets.isEmpty || s.analyze || s.freeze || s.full || s.skipLocked || s.disableSkipping || s.skipStats) then
    throw .combination
  return s

inductive Work where
  | database | databaseStats
  | relations (selected : List (PrivilegeContract.ObjectId × List Name))
  deriving Repr, BEq, DecidableEq

def resolve (state : PrivilegeContract.State) (t : MaintenanceTarget) :
    Option (PrivilegeContract.ObjectId × List Name) := do
  let o ← PrivilegeContract.resolve state .table t.relation
  guard (o.owner == state.currentUser && t.columns.Nodup && t.columns.all o.columns.contains)
  return (o.id,t.columns)

inductive Selection (cmd : Maintenance) (rules : Settings) :
    Option PrivilegeContract.State → Work → Prop where
  | entire (unspecified : cmd.targets = []) : Selection cmd rules state (if rules.onlyStats then .databaseStats else .database)
  | listed (present : cmd.targets ≠ []) (wellFormed : PrivilegeContract.wellFormed state = true)
      (targets : cmd.targets.mapM (resolve state) = some out) : Selection cmd rules (some state) (.relations out)

structure Certificate (state : Option PrivilegeContract.State) (phase : Phase) (cmd : Maintenance) where
  settings : Settings
  work : Work
  effective : interpret cmd = .ok settings
  transaction : phase ≠ .failed ∧ (cmd.vacuum = true → phase = .idle)
  selected : Selection cmd settings state work

end SQLean.MaintenanceContract
