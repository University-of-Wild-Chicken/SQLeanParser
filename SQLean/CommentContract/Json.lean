import SQLean.CommentContract.Spec
import Lean.Data.Json
namespace SQLean.CommentContract
open Lean (Json toJson)

def Class.label : Class → String
  | .pgClass => "pg_class" | .pgNamespace => "pg_namespace" | .pgDatabase => "pg_database"
  | .pgTablespace => "pg_tablespace" | .pgAuthid => "pg_authid"
instance : Lean.ToJson Class := ⟨fun cl => toJson cl.label⟩
instance : Lean.FromJson Class := ⟨fun j => do
  match ← j.getStr? with
  | "pg_class" => pure .pgClass | "pg_namespace" => pure .pgNamespace | "pg_database" => pure .pgDatabase
  | "pg_tablespace" => pure .pgTablespace | "pg_authid" => pure .pgAuthid | _ => throw "unsupported PostgreSQL comment catalog"⟩
deriving instance Lean.FromJson, Lean.ToJson for Attribute
deriving instance Lean.FromJson, Lean.ToJson for Object
deriving instance Lean.FromJson, Lean.ToJson for Address
deriving instance Lean.FromJson, Lean.ToJson for Description
deriving instance Lean.FromJson, Lean.ToJson for State

def decode (source : String) : Except String State := do
  let raw ← Json.parse source
  let result : State ← Lean.fromJson? raw
  unless toJson result == raw do throw "Missing or unmodeled comment snapshot fields"
  return result

/-- One source of object and description facts per statement. -/
def decodeSource (source : String) (explicit : Option String) : Except String (Option State) := do
  let embedded := (← (← Json.parse source).getObj?).get? "commentState"
  match explicit, embedded with
  | some _, some _ => throw "Supply commentState or --comment-state, not both"
  | some raw, none => return some (← decode raw)
  | none, some obj => return some (← decode obj.compress)
  | none, none => return none

end SQLean.CommentContract
