import SQLean.SchemaMoveContract.Spec
import SQLean.CatalogObjectContract.Checker
namespace SQLean.SchemaMoveContract
open Advanced SelectContract
open Lean (Json fromJson? toJson FromJson ToJson)
deriving instance FromJson, ToJson for Location
deriving instance FromJson, ToJson for Extension
deriving instance FromJson, ToJson for State
deriving instance ToJson for Output

def decode (source : String) : Except String (Option State) := do
  let some raw := (← (← Json.parse source).getObj?).get? "schemaMoveState" | return none
  let s : State ← fromJson? raw
  unless toJson s == raw do throw "Unexpected schema relocation metadata"
  return some s

private def failure : RenameContract.Issue → Failure
  | .outside => unsupported "schema_move.catalog" "Supply the closed object addresses, namespace columns, permissions and dependencies for this move"
  | .sql e => invalid ("postgresql." ++ e) "The PostgreSQL namespace relocation precondition failed"

def check (snapshot : Option State) (cmd : SchemaMove) (fuel : Nat := 1024) :
    Except Failure (Certificate snapshot cmd) := do
  if fuel == 0 then throw exhausted
  let ⟨raw⟩ ← (show Except Failure (PLift (actionError cmd = none)) from
    match actionError cmd with
    | none => .ok ⟨rfl⟩
    | some code => .error (failure (.sql code)))
  match h : snapshot with
  | none => throw (failure .outside)
  | some s =>
    if wf : legal s then
      match found : resolve s cmd.target with
      | .error e => throw (failure e)
      | .ok b =>
        match moved : plan s cmd b with
        | .error e => throw (failure e)
        | .ok (dst,rows) =>
          let out := relocate s dst rows
          if post : legal (successor s out) then
            return ⟨s,raw,h,wf,b,found,dst,rows,moved,out,rfl,post⟩
          throw (invalid "schema_move.catalog" "Inconsistent resulting namespace inventory")
    else throw (invalid "schema_move.catalog" "Inconsistent namespace relocation snapshot")

end SQLean.SchemaMoveContract
