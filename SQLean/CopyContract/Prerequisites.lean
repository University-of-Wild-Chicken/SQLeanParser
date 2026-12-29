import SQLean.CopyContract.Checker
import SQLean.ObjectPrerequisites

namespace SQLean.CopyContract
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 with UTF8 and the modeled COPY options. A failed prerequisite leaves the first SQLSTATE open.",
  "Relation visibility, column privileges and snapshot eligibility must match the COPY inventory.",
  "Data, external files and programs, triggers and execution-time constraints remain external."]

structure Inspection (source : String) (cmd : CopyCommand) where
  context : ObjectPrerequisites.Compact source
  possible : Bool
  checked : feasible cmd = possible

def inspect? (source : String) (cmd : CopyCommand) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,_,rfl⟩

theorem Inspection.refutes (r : Inspection source cmd) (h : r.possible = false) :
    ¬ Nonempty (Certificate p ts state cmd) :=
  excludes (r.checked.trans h)

/-- A closed query can be checked with no relation grants and all external
channels denied. Its result and options then transport to every well-formed
inventory for the same empty table list. -/
structure Protocol (p : Profile) (cmd : CopyCommand) where
  closed : independent cmd = true
  witness : Certificate p [] (some ⟨"postgres",false,false,false,[],none⟩) cmd

def protocol? (p : Profile) (cmd : CopyCommand) (fuel : Nat) : Option (Protocol p cmd) := do
  if h : independent cmd then
    let c ← (check p [] (some ⟨"postgres",false,false,false,[],none⟩) cmd fuel).toOption
    return ⟨h,c⟩
  none

def Protocol.forInventory (r : Protocol p cmd) (s : State) (wf : wellFormed [] s = true) :
    Certificate p [] (some s) cmd :=
  r.witness.transport r.closed s wf

private def describe : CopySubject → Json
  | .relation id cols => Json.mkObj [("kind",toJson "relation"),
    ("path",toJson (id.database.toList ++ id.schema.toList ++ [id.name])), ("columns",toJson cols)]
  | .merge .. => Json.mkObj [("kind",toJson "merge")]
  | .selectInto .. => Json.mkObj [("kind",toJson "selectInto")]
  | .statement (.query _) => Json.mkObj [("kind",toJson "query")]
  | .statement _ | .mutation _ => Json.mkObj [("kind",toJson "mutation")]

private def channel : CopyEndpoint → String
  | .stdin | .stdout => "protocol"
  | .file _ => "file"
  | .program _ => "program"

def Inspection.json (r : Inspection source cmd) : Json :=
  let reason := if !validOptions cmd then "options" else if !validDestination cmd then "destination"
    else if !r.possible then "subject" else "lookup"
  Json.mkObj [("kind",toJson "copy-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson (if r.possible then "unsupported" else "invalid")),
    ("resolution",toJson reason), ("subject",describe cmd.subject),
    ("channel",toJson (channel cmd.endpoint)), ("input",toJson cmd.fromInput),
    ("filter",toJson cmd.predicate.isSome), ("options",toJson (cmd.options.map Prod.fst)),
    ("conditions",toJson conditions), ("obligations",Lean.Json.arr #[Json.mkObj [
      ("field",toJson "copyState"), ("type",toJson "CopyContract.State")]])]

end SQLean.CopyContract
