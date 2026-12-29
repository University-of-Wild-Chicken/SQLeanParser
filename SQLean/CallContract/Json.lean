import SQLean.CallContract.Spec
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Lean.Data.Json

namespace SQLean.CallContract
open Lean

private def metadata (source : String) : Except String (Option (List String × List String × Option DropConditions)) := do
  let fields ← (← Json.parse source).getObj?
  let some state := fields.get? "routineRegistry" | return none
  for (key, _) in (← state.getObj?).toList do
    unless ["searchPath", "definitions", "dropConditions"].contains key do throw s!"unknown routineRegistry field {key}"
  let path ← state.getObjValAs? (List String) "searchPath"
  let sources ← state.getObjValAs? (List String) "definitions"
  let conditions ← match (← state.getObj?).get? "dropConditions" with
    | none => pure none
    | some c => do
      for (key, _) in (← c.getObj?).toList do
        unless ["mayDropAll", "noDependents"].contains key do throw s!"unknown routineRegistry.dropConditions field {key}"
      pure (some (DropConditions.mk (← c.getObjValAs? Bool "mayDropAll") (← c.getObjValAs? Bool "noDependents")))
  return some (path, sources, conditions)

inductive DecodeError where
  | metadata (message : String)
  | unsupported (message : String)

/-- Overload lookup sees procedure and window declarations before checking
the requested callable kind. Their names still compete when the narrower
invocation checker cannot materialize the signature or body. -/
def visibleRoutineNames (source : String) : Except String (List String) := do
  let some (path, sources, _) ← metadata source | return []
  let entries ← sources.mapM fun sql => do
    match Advanced.parse sql with
    | .ok (.routine r) => pure (r.schema, r.name)
    | .ok (.routineDeclaration r) | .ok (.quotedRoutine r _) => pure (r.schema, r.name)
    | _ => throw "Cannot determine a stored routine name"
  return entries.filterMap fun (schema, name) =>
    if schema.all path.contains then some name else none

def decodeState (source : String) : Except DecodeError (Option (Registry × List String)) := do
  let some (path, sources, conditions) ← (metadata source).mapError DecodeError.metadata | return none
  let definitions ← sources.mapM fun sql => do
    match Advanced.parse sql with
    | .ok (.routine r) =>
      if r.writtenTypes.isEmpty then return r
      -- Stored signatures contain type OIDs. Ordinary array dimensions and
      -- built-in modifiers normalize independently of the current table schema.
      unless r.typeColumns.isEmpty && r.writtenTypes.all (fun (_,t) => t matches .named _) do
        throw (.unsupported "Supply the stored routine signature after resolving catalog-dependent type names")
      match RoutineContract.resolveSignature [] r with
      | .ok stored => return stored
      | .error _ => throw (.unsupported "Supply the stored routine type after checking its written modifiers")
    | .ok _ => throw (.metadata "A routineRegistry entry requires a CREATE PROCEDURE or CREATE FUNCTION definition")
    | .error e =>
      match PostgresGrammar.parse sql with
      | .ok _ => throw (.unsupported s!"Routine definition outside the typed profile: {e}")
      | .error _ => throw (.metadata s!"Cannot parse a PostgreSQL routine definition: {e}")
  return some (⟨path, definitions, conditions⟩, sources)

def decodeRegistry (source : String) : Except DecodeError (Option Registry) := do
  return (← decodeState source).map Prod.fst

def decodeCreation (source : String) : Except String (Option CreationContext) := do
  let fields ← (← Json.parse source).getObj?
  let some value := fields.get? "routineCreation" | return none
  for (key, _) in (← value.getObj?).toList do
    unless ["currentSchema", "namespaces", "writableSchemas", "mayReplaceAll"].contains key do
      throw s!"unknown routineCreation field {key}"
  return some ⟨← value.getObjValAs? (Option String) "currentSchema", ← value.getObjValAs? (List String) "namespaces",
    ← value.getObjValAs? (List String) "writableSchemas", ← value.getObjValAs? Bool "mayReplaceAll"⟩

def registryJson (after before : Registry) (sources : List String) : Json :=
  let original := before.definitions.zip sources
  let remaining := after.definitions.map fun r =>
    (original.find? (fun (old,_) => old == r)).map Prod.snd |>.getD (Advanced.renderPostgres (.routine r))
  Json.mkObj ([("searchPath", toJson after.searchPath), ("definitions", toJson remaining)] ++
    after.dropConditions.toList.map fun c => ("dropConditions", Json.mkObj [
      ("mayDropAll", toJson c.mayDropAll), ("noDependents", toJson c.noDependents)]))

end SQLean.CallContract
