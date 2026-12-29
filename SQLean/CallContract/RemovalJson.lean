import SQLean.AdvancedPretty
import SQLean.CallContract.Removal
import SQLean.CallContract.Checker
import SQLean.InitialCatalog.Spec
import Lean.Data.Json

namespace SQLean.CallContract.Removal
open Advanced SelectContract
open Lean (Json toJson)

private def exampleRoutine (cmd : DropRoutine) : Routine :=
  {name := cmd.name, schema := some (cmd.schema.getD "public")
   arguments := cmd.types.map fun t => ⟨none,dropAlias t,.input⟩
   result := if cmd.kind == .procedure then .procedure else .scalar ⟨.int,[]⟩
   body := if cmd.kind == .procedure then .plpgsql .done else .directReturn 1}

/-- Closed registries witness that the same input command can remove a
routine or lack authority to remove it. Neither witness describes the caller. -/
def check? (p : Profile) (tabs : Catalog) (cmd : DropRoutine) : Option (Plan p tabs cmd) := do
  guard (cmd.schema.all (· == "public") && !InitialCatalog.routineNames.contains cmd.name &&
         !cmd.name.startsWith "_pg_")
  if ok : cmd.types.all (fun t => RoutineContract.signatureType (dropAlias t)) = true then
    let reg : Registry := ⟨["public"],[exampleRoutine cmd],some ⟨true,true⟩⟩
    let .ok cert := checkDrop p tabs (some reg) cmd | none
    let denied := {reg with dropConditions := none}
    let .ok valid := checkRegistry p tabs denied 1024 | none
    if proof : cert.removed.isSome = true ∧ (choose denied cmd).isNone = true then
      return ⟨ok,⟨reg,cert,proof.1⟩,⟨denied,valid.down,no_transition ok (Option.isNone_iff_eq_none.mp proof.2)⟩⟩
    none
  else none

def conditions := [
  "The effective search path and complete ordinary routine registry determine the visible exact input identity. Stock types and aliases are unshadowed. Procedure lookup also checks the full argument list.",
  "An absent identity is a no-op only with IF EXISTS. Otherwise one visible routine of the requested kind is required, with authority and no dependent objects even under CASCADE.",
  "All declarations must validate in the input and survivor registries. Extension ownership, concurrent changes, event triggers and execution are external."]

def Plan.report (_plan : Plan p tabs cmd) : Json :=
  Json.mkObj [("kind","conditional-routine-removal"),("schema",toJson cmd.schema),("name",toJson cmd.name),
    ("target",toJson (match cmd.kind with
      | .function => "function" | .procedure => "procedure" | .routine => "routine")),
    ("inputTypes",toJson (cmd.types.map fun t => (dropAlias t).toSql)),
    ("whenAbsent",toJson (if cmd.ifExists then "unchanged" else "excluded")),
    ("whenPresent","remove-exact-identity"),("survivors","preserve-order-and-revalidate"),
    ("requiresNoDependents",toJson true)]

end SQLean.CallContract.Removal
