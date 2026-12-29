import SQLean.SequenceContract.TargetSpec
import SQLean.SequenceContract.PrerequisiteJson
import SQLean.ClosedAlter.Checker

namespace SQLean.SequenceContract.Target
open Advanced
open Lean (Json toJson)

inductive Result where
  | missing
  | skip
  | owner

def Result.code : Result → Option String
  | .missing => some "sequence.missing_relation"
  | .owner => some "sequence.missing_owner"
  | .skip => none

structure Decision (source : String) (cmd : SequenceDDL) where
  relation : SequenceName
  lookup : ClosedAlter.Lookup source relation.name
  result : Result
  proof : ∀ s ts grants actor, Complete lookup.tables InitialCatalog.relationNames s relation →
    match result with
    | .skip => closed s relation = true → TransitionWith grants s ts actor cmd s
    | _ => ∀ out, ¬ TransitionWith grants s ts actor cmd out

private def owner? (source : String) :
    (cmd : SequenceDDL) → Option (Decision source cmd)
  | ⟨_,false,_,opts,_⟩ => do
    match h : ownedOption opts with
    | some (some col) =>
      let found ← ClosedAlter.lookup? source col.table.schema col.table.name
      return ⟨col.table,found,.owner,fun _ _ _ _ cover _ => noWrite (absent found.absent cover) h⟩
    | _ => none
  | _ => none

def inspect? (source : String) (cmd : SequenceDDL) : Option (Decision source cmd) := do
  match h : cmd with
  | ⟨false,false,ref,_,.permanent⟩ =>
    if let some miss := ClosedAlter.lookup? source ref.schema ref.name then
      return ⟨ref,miss,.missing,fun _ _ _ _ cover _ => by
        rw [h]; exact noAlter (absent miss.absent cover)⟩
    owner? source cmd
  | ⟨false,true,⟨none,n⟩,_::_,.permanent⟩ =>
    let miss ← ClosedAlter.lookup? source none n
    return ⟨⟨none,n⟩,miss,.skip,fun _ _ _ _ cover registered => by
      rw [h]; exact skip (absent miss.absent cover) registered (by simp)⟩
  | _ => owner? source cmd

def conditions := [
  "The supplied tables, named key indexes and stock relation names cover all relations in the requested schema or effective search path, including temporary tables and sequences.",
  "Top-level PostgreSQL 16.15 with stable lookup, writable session and no hooks. A guarded miss skips the options. An unguarded miss excludes a write without selecting the first SQLSTATE."]

def Decision.json {source cmd} (d : Decision source cmd) (base : Prerequisites.Report source cmd) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson (if d.result.code.isSome then "invalid" else "valid")),
    ("resolution",toJson "closed-relations"),("obligations",Json.arr #[]),
    ("missingRelation",toJson (d.relation.schema.toList ++ [d.relation.name])),
    ("obstruction",toJson d.result.code),("conditions",toJson conditions)]
  fields.foldl (fun j p => j.setObjVal! p.1 p.2) base.json

end SQLean.SequenceContract.Target
