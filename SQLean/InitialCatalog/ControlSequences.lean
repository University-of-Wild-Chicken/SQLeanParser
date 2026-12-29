import SQLean.InitialCatalog.Definitions
import SQLean.InitialCatalog.Roles
import SQLean.SequenceContract.Creation
import SQLean.SequenceContract.Checker
import SQLean.SequenceContract.Json

/-!
Project a single initially missing sequence into the full sequence checker.
AS int2, int4 and int8 are looked up before numeric input conversion. A
guarded ALTER skips option processing when the target or its schema is
absent. The report exports only the affected counter, never this partial
inventory as the input to another command.
-/
namespace SQLean.InitialCatalog.ControlSequences
open Advanced
open Lean (Json toJson)

private def userSchema (ns : Name) : Bool :=
  TableNamespace.idOK ns && !ns.startsWith "pg_" && (ns == "public" || unknownSchema ns)

private def available : SequenceOption → Bool
  | .asNamed [n] => TableNamespace.idOK n
  | .asNamed [ns,n] => (ns == "pg_catalog" || userSchema ns) && TableNamespace.idOK n
  | .asNamed _ | .asInterval (some _) => false
  | .owned (some c) =>
    TableNamespace.idOK c.column && TableNamespace.idOK c.table.name &&
      c.table.schema.any (fun ns => userSchema ns && unknownSchema ns)
  | _ => true

/-- The stock path has no temporary type hiding the integer OIDs.
The relation inventory is closed only for the requested, absent name.
No assertion is made about unlisted relations or dependent columns. -/
def initial (cmd : SequenceDDL) : SequenceContract.State :=
  let typeNames := cmd.options.filterMap fun
    | .asNamed names => names.getLast?
    | _ => none
  { roles := roleState
    types := { searchPath := ["pg_catalog","public"], creationSchema := some "public"
               enums := [], relations := [], closedNamespaces := ["public"], database := some "postgres" }
    sequences := { actor := roleState.schema.currentUser, closedNames := [cmd.target.name]
                   closedTypeNames := typeNames.eraseDups, createSchemas := ["public"]
                   usageSchemas := ["pg_catalog","public"], defaultAclSchemas := ["public"]
                   tables := [], entries := [], tempPrivilege := true } }

private def inspect (cmd : SequenceDDL) :=
  let s := initial cmd
  SequenceContract.check [] (some s.roles.schema) (some s.roles.roles) (some s.types) (some s.sequences) cmd

private def persistenceConflict (cmd : SequenceDDL) : Bool :=
  cmd.create && cmd.options.isEmpty &&
    ((cmd.persistence == .temporary && cmd.target.schema == some "public") ||
     (cmd.persistence == .unlogged && cmd.target.schema == some "pg_temp"))

private abbrev Checked (cmd : SequenceDDL) :=
  let s := initial cmd
  SequenceContract.Certificate [] (some s.roles.schema) (some s.roles.roles) (some s.types) (some s.sequences) cmd

inductive Evidence (cmd : SequenceDDL) where
  | installed (cert : Checked cmd) (accepted : inspect cmd = .ok cert)
      (row : SequenceContract.Row) (only : cert.output.sequences.entries = [row])
      (valid : row.params.legal = true) (unused : row.params.called = false)
  | skipped (cert : Checked cmd) (accepted : inspect cmd = .ok cert)
      (unmodified : cert.output = cert.before)
  | rejected (issue : SelectContract.Diagnostic) (failure : inspect cmd = .error (.invalid issue))
      (excluded : ∀ cert, inspect cmd ≠ .ok cert)
  | persistence (conflict : persistenceConflict cmd = true)
      (invalid : SequenceContract.Creation.locationOK cmd = false)

private def eligible (cmd : SequenceDDL) : Bool :=
  TableNamespace.idOK cmd.target.name && !relationNames.contains cmd.target.name &&
  cmd.target.schema.all userSchema &&
  -- A structural error stops the option scan before type and owner resolution.
  ((SequenceContract.scanIssue [] cmd.options).isSome || cmd.options.all available) &&
  (if cmd.create then
    -- A fresh backend has not yet allocated its temporary namespace.
    -- For TEMP admit only pre-creation input failures, never a guessed OID.
    cmd.persistence != .temporary || (cmd.target.schema.isNone && !cmd.conditional)
   else cmd.conditional && cmd.target.schema.isSome && cmd.persistence == .permanent)

private theorem skipped_eq {s out : SequenceContract.State} {actor} {cmd : SequenceDDL}
    (step : SequenceContract.Transition s [] actor cmd out)
    (shape : cmd = ⟨false,true,cmd.target,cmd.options,.permanent⟩)
    (missed : SequenceContract.findRelation s cmd.target = none) : out = s := by
  rw [shape] at step
  exact SequenceContract.TransitionWith.absent step missed

private def derive (cmd : SequenceDDL) : Option (Evidence cmd) := do
  if h : persistenceConflict cmd then
    if bad : SequenceContract.Creation.locationOK cmd = false then
      return .persistence h bad
    none
  guard (eligible cmd)
  match h : inspect cmd with
  | .ok cert =>
    if cmd.create then
      match only : cert.output.sequences.entries with
      | [row] =>
        if valid : row.params.legal then
          if unused : row.params.called = false then return .installed cert h row only valid unused
        none
      | _ => none
    else
      if shape : cmd = ⟨false,true,cmd.target,cmd.options,.permanent⟩ then
        if missed : SequenceContract.findRelation cert.before cmd.target = none then
          return .skipped cert h (skipped_eq cert.valid shape missed)
      none
  | .error (.invalid issue) =>
    guard (issue.code.startsWith "postgresql.")
    return .rejected issue h (by intro cert; rw [h]; exact nofun)
  | _ => none

structure Certificate (cmd : SequenceDDL) where
  evidence : Evidence cmd
  selected : derive cmd = some evidence

def check? (reason : String) (cmd : SequenceDDL) : Option (Certificate cmd) := do
  guard (reason == "sequence.catalog")
  -- Keep the earlier definition and standalone DDL judgments authoritative.
  guard (Definitions.sequence cmd).isNone
  match h : derive cmd with
  | some e => return ⟨e,h⟩
  | none => none

variable {cmd : SequenceDDL}

theorem Certificate.unique (a b : Certificate cmd) : a.evidence = b.evidence :=
  Option.some.inj (a.selected.symm.trans b.selected)

theorem persistence_excludes_plan {cmd : SequenceDDL}
    (bad : SequenceContract.Creation.locationOK cmd = false) :
    ¬ Nonempty (SequenceContract.Creation.Plan cmd) := by
  rintro ⟨plan⟩
  have h := plan.location
  simp [bad] at h

def Certificate.issue (c : Certificate cmd) : Option SelectContract.Diagnostic :=
  match c.evidence with
  | .rejected issue .. => some issue
  | .persistence .. => some ⟨"postgresql.42P16","Sequence persistence is incompatible with its schema"⟩
  | _ => none

def Certificate.unchanged (c : Certificate cmd) : Bool :=
  c.evidence matches .skipped ..

def Certificate.rule (c : Certificate cmd) : String :=
  match c.evidence with
  | .installed .. => "create"
  | .skipped .. => "missing-target"
  | .rejected .. => "sequence-check"
  | .persistence .. => "persistence"

def Certificate.fields (c : Certificate cmd) : List (String × Json) :=
  let fields : List (String × Json) := match c.evidence with
    | .installed _ _ row .. => [("outputSequence",toJson row)]
    | .skipped .. => [("skipped",toJson true)]
    | _ => []
  let sqlstate := c.issue.map (fun d => (d.code.dropPrefix "postgresql.").toString)
  ("controlSequence",Json.mkObj [("rule",toJson c.rule),("sqlstate",toJson sqlstate)]) :: fields

def conditions := Definitions.conditions ++
  ["Unmodified pg_catalog types and no temporary or user-defined objects. The creation namespace is public, with no existing target and no custom default ACLs. Each command runs independently as the bootstrap superuser. No concurrent changes or storage failures."]

end SQLean.InitialCatalog.ControlSequences
