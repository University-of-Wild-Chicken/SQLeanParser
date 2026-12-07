import SQLean.TransactionContract
import SQLean.SelectContract.Profile

namespace SQLean.TwoPhaseContract
open Advanced SelectContract

def profileName := "sqlean-pg16-two-phase-transaction-v0.1"

structure Entry where
  gid : String
  owner : Name
  database : Name
  deriving Repr, BEq, Inhabited

/-- All prepared transactions in the cluster, under a stable snapshot on a primary.
The flags describe actions of the transaction being prepared. -/
structure Site where
  database : Name
  role : Name
  superuser : Bool
  maxPrepared : Nat
  entries : List Entry
  accessedTemporary : Bool
  exportedSnapshot : Bool
  pendingNotify : Bool
  deriving Repr, BEq, Inhabited

def gidValid (gid : String) : Bool := gid.utf8ByteSize < 200 && !gid.toList.contains '\u0000'

def Site.wellFormed (s : Site) : Bool :=
  !s.database.isEmpty && !s.role.isEmpty && (s.entries.map (·.gid)).Nodup &&
    s.entries.length ≤ s.maxPrepared && s.entries.all (fun e => gidValid e.gid && !e.owner.isEmpty && !e.database.isEmpty)

def Site.find (s : Site) (gid : String) := s.entries.find? (·.gid == gid)
def Site.add (s : Site) (gid : String) := s.entries ++ [⟨gid,s.role,s.database⟩]
def Site.remove (s : Site) (gid : String) := s.entries.filter (·.gid != gid)

def prepareIssue (s : Site) (gid : String) : Option String :=
  if s.accessedTemporary || s.exportedSnapshot then some "0A000"
  else if !gidValid gid then some "22023"
  else if s.maxPrepared == 0 then some "55000"
  else if (s.find gid).isSome then some "42710"
  else if s.entries.length ≥ s.maxPrepared then some "53200"
  else if s.pendingNotify then some "0A000"
  else none

def finishIssue (s : Site) (gid : String) : Option String :=
  match s.find gid with
  | none => some "42704"
  | some e => if e.owner != s.role && !s.superuser then some "42501"
    else if e.database != s.database then some "0A000" else none

/-- A successful command always leaves the session idle. Finishing either way
removes the same GID, but produces a different completion tag. -/
inductive Transition : TransactionContract.State → Option Site → TwoPhaseCommand →
    Option (List Entry) → String → Prop where
  | idle (wf : site.all Site.wellFormed = true) : Transition .idle site (.prepare gid) (site.map (·.entries)) "ROLLBACK"
  | aborted (wf : site.all Site.wellFormed = true) : Transition (.failed b) site (.prepare gid) (site.map (·.entries)) "ROLLBACK"
  | prepare (wf : s.wellFormed = true) (admitted : prepareIssue s gid = none) :
      Transition (.active b) (some s) (.prepare gid) (some (s.add gid)) "PREPARE TRANSACTION"
  | finish (wf : s.wellFormed = true) (admitted : finishIssue s gid = none) :
      Transition .idle (some s) (.finish commit gid) (some (s.remove gid))
        (if commit then "COMMIT PREPARED" else "ROLLBACK PREPARED")

theorem rejectedPrepare (h : prepareIssue s gid = some code) :
    ¬ Transition (.active b) (some s) (.prepare gid) out tag := by
  intro derivation
  cases derivation <;> simp_all

theorem rejectedFinish (h : finishIssue s gid = some code) :
    ¬ Transition .idle (some s) (.finish commit gid) out tag := by
  intro derivation
  cases derivation <;> simp_all

structure Certificate (state : TransactionContract.State) (site : Option Site) (cmd : TwoPhaseCommand) where
  entries : Option (List Entry)
  tag : String
  valid : Transition state site cmd entries tag

private def rejected (code : String) : Failure := .invalid ⟨"postgresql." ++ code,"PostgreSQL rejects this two-phase transaction command"⟩
private def missing : Failure := .unsupported ⟨"two_phase.inventory","Supply the cluster's prepared transactions and the session's effective settings"⟩

def check : (state : TransactionContract.State) → (site : Option Site) → (cmd : TwoPhaseCommand) →
    Except Failure (Certificate state site cmd)
  | .idle, site, .prepare _ =>
    if wf : site.all Site.wellFormed then pure ⟨_,_,.idle wf⟩
    else throw (.invalid ⟨"two_phase.inventory","Inconsistent prepared transaction inventory"⟩)
  | .failed _, site, .prepare _ =>
    if wf : site.all Site.wellFormed then pure ⟨_,_,.aborted wf⟩
    else throw (.invalid ⟨"two_phase.inventory","Inconsistent prepared transaction inventory"⟩)
  | .active _, _, .finish .. => throw (rejected "25001")
  | .failed _, _, .finish .. => throw (rejected "25P02")
  | .active _, none, .prepare _ | .idle, none, .finish .. => throw missing
  | .active _, some s, .prepare gid => do
    if wf : s.wellFormed then
      match h : prepareIssue s gid with
      | some code => throw (rejected code)
      | none => return ⟨_,_,.prepare wf h⟩
    else throw (.invalid ⟨"two_phase.inventory","Inconsistent prepared transaction inventory"⟩)
  | .idle, some s, .finish _ gid => do
    if wf : s.wellFormed then
      match h : finishIssue s gid with
      | some code => throw (rejected code)
      | none => return ⟨_,_,.finish wf h⟩
    else throw (.invalid ⟨"two_phase.inventory","Inconsistent prepared transaction inventory"⟩)

end SQLean.TwoPhaseContract
