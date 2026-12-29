import SQLean.DefinitionPrerequisiteJson

namespace SQLean.ClusterPrerequisites
open Advanced
open Lean (Json toJson)

/-- A validated table snapshot says nothing about cluster objects.
A named current database, namespace or another registered catalog selects
a different profile. An empty raw variable list is immaterial. -/
structure Projection (source : String) : Prop where
  decoded : DefinitionPrerequisites.decode source = some ⟨.unspecified,none⟩

def projection? (source : String) : Option (PLift (Projection source)) :=
  match h : DefinitionPrerequisites.decode source with
  | some ⟨.unspecified,none⟩ => some ⟨⟨h⟩⟩
  | _ => none

def role : SchemaRole → Json
  | .named n => Json.mkObj [("kind","named"),("name",toJson n)]
  | .currentRole => Json.mkObj [("kind","current-role")]
  | .currentUser => Json.mkObj [("kind","current-user")]
  | .sessionUser => Json.mkObj [("kind","session-user")]
  | .publicRole => Json.mkObj [("kind","public")]

def obligation (field type : String) :=
  Json.mkObj [("field",toJson field),("type",toJson type)]

def roles := [
  obligation "schemaState" "SchemaContract.Context",
  obligation "roleCatalog" "RoleContract.Catalog"]

end SQLean.ClusterPrerequisites
