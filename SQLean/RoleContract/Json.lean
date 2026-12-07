import SQLean.RoleContract.Spec
import SQLean.DatabaseJson
import SQLean.GucContract.Json
import SQLean.SchemaContract.Json

namespace SQLean.RoleContract
open Lean (Json toJson)
open Advanced

private def readFlag (word : String) : Except String RoleFlag :=
  match RoleFlag.all.find? (·.label == word) with
  | some f => .ok f
  | none => .error s!"unknown role flag {word}"

private def exactKeys (j : Json) (names : List String) : Except String Unit := do
  for (key,_) in (← j.getObj?).toList do
    unless names.contains key do throw s!"unknown membership catalog field {key}"

private def decodeGraph (j : Json) : Except String MembershipGraph := do
  exactKeys j ["edges","objectClear","databaseOwner","databaseCreateGrantees","publicDatabaseCreate"]
  let edges ← (← (← j.getObjVal? "edges").getArr?).toList.mapM fun r => do
    exactKeys r ["role","member","grantor","admin","inherit","set"]
    return Membership.mk (← r.getObjValAs? String "role") (← r.getObjValAs? String "member")
      (← r.getObjValAs? String "grantor") (← r.getObjValAs? Bool "admin")
      (← r.getObjValAs? Bool "inherit") (← r.getObjValAs? Bool "set")
  return ⟨edges, ← j.getObjValAs? (List String) "objectClear", ← j.getObjValAs? String "databaseOwner",
    ← j.getObjValAs? (List String) "databaseCreateGrantees", ← j.getObjValAs? Bool "publicDatabaseCreate"⟩

private def graphJson (g : MembershipGraph) := Json.mkObj [
  ("edges",toJson (g.edges.map fun e => Json.mkObj [("role",toJson e.role),("member",toJson e.member),
    ("grantor",toJson e.grantor),("admin",toJson e.admin),("inherit",toJson e.inheritRole),("set",toJson e.setRole)])),
  ("objectClear",toJson g.objectClear),("databaseOwner",toJson g.databaseOwner),
  ("databaseCreateGrantees",toJson g.databaseCreateGrantees),("publicDatabaseCreate",toJson g.publicDatabaseCreate)]

private def readSettings (j : Json) : Except String Settings := do
  exactKeys j ["databases","rows","current","databaseInfo","customParameters"]
  let rows ← (← (← j.getObjVal? "rows").getArr?).toList.mapM fun row => do
    exactKeys row ["role","database","values"]
    let vals ← (← (← row.getObjVal? "values").getArr?).toList.mapM fun val => do
      exactKeys val ["name","value"]
      return (← val.getObjValAs? String "name", ← val.getObjValAs? String "value")
    return ConfigRow.mk (← row.getObjValAs? (Option String) "role") (← row.getObjValAs? (Option String) "database") vals
  let cur ← ((← j.getObj?).get? "current").mapM fun value => do
    exactKeys value ["enable_seqscan","enable_indexscan","enable_hashjoin"]
    GucContract.values value
  let db ← ((← j.getObj?).get? "databaseInfo").mapM decodeDatabaseInventory
  let parameters ← ((← j.getObj?).get? "customParameters").mapM fun ps => do
    (← ps.getArr?).toList.mapM fun p => do
      exactKeys p ["name","reservedPrefix","setGranted","current"]
      return CustomParameter.mk (← p.getObjValAs? String "name") (← p.getObjValAs? Bool "reservedPrefix")
        (← p.getObjValAs? Bool "setGranted") (← p.getObjValAs? (Option String) "current")
  return ⟨← j.getObjValAs? (List String) "databases",rows,cur,db,parameters⟩

private def settingsJson (s : Settings) : Json :=
  let rows := s.rows.map fun row =>
    let vals := row.values.map (fun (n,v) => Json.mkObj [("name",toJson n),("value",toJson v)])
    Json.mkObj [("role",toJson row.role),("database",toJson row.database),("values",toJson vals)]
  let j := Json.mkObj [("databases",toJson s.databases),("rows",toJson rows)]
  let j := (s.customParameters.map (fun ps => j.setObjVal! "customParameters" (toJson (ps.map (fun p =>
    Json.mkObj [("name",toJson p.name),("reservedPrefix",toJson p.reservedPrefix),("setGranted",toJson p.setGranted),
      ("current",toJson p.current)]))))).getD j
  let j := (s.databaseInfo.map (fun d => j.setObjVal! "databaseInfo" (toJson d))).getD j
  match s.current with
  | none => j
  | some cur => j.setObjVal! "current" (GucContract.valuesJson cur)

def decode? (source : String) : Except String (Option Catalog) := do
  let some j := (← (← Lean.Json.parse source).getObj?).get? "roleCatalog" | return none
  for (key,_) in (← j.getObj?).toList do
    unless ["bootstrap","entries","memberships","settings","selfGrant"].contains key do throw s!"unknown roleCatalog field {key}"
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM fun row => do
    for (key,_) in (← row.getObj?).toList do
      unless ["name","flags","admin","dropClear","passwordFree","connectionLimit","validUntil"].contains key do throw s!"unknown role entry field {key}"
    return Entry.mk (← row.getObjValAs? String "name") (← (← row.getObjValAs? (List String) "flags").mapM readFlag)
      (← row.getObjValAs? Bool "admin") (← row.getObjValAs? Bool "dropClear") (← row.getObjValAs? Bool "passwordFree")
      (← ((← row.getObj?).get? "connectionLimit").mapM Lean.fromJson?)
      (← ((← row.getObj?).get? "validUntil").mapM Lean.fromJson?)
  let graph ← ((← j.getObj?).get? "memberships").mapM decodeGraph
  let cfg ← ((← j.getObj?).get? "settings").mapM readSettings
  return some ⟨← j.getObjValAs? String "bootstrap",entries,graph,cfg,← ((← j.getObj?).get? "selfGrant").mapM Lean.fromJson?⟩

def schemaJson (s : SchemaContract.Context) := Json.mkObj [("roles",toJson s.roles),("currentUser",toJson s.currentUser),
  ("sessionUser",toJson s.sessionUser),("settableRoles",toJson s.settableRoles),("databaseCreate",toJson s.databaseCreate),
  ("namespaces",SchemaContract.namespacesJson s.namespaces)]

def catalogJson (s : Catalog) : Json :=
  let entries := s.entries.map fun e =>
    let row := Json.mkObj [("name",toJson e.name),("flags",toJson (e.flags.map RoleFlag.label)),("admin",toJson e.admin),
      ("dropClear",toJson e.dropClear),("passwordFree",toJson e.passwordFree)]
    let row := (e.connectionLimit.map (fun n => row.setObjVal! "connectionLimit" (toJson n))).getD row
    (e.validUntil.map (fun ts => row.setObjVal! "validUntil" (toJson ts))).getD row
  let main := Json.mkObj [("bootstrap",toJson s.bootstrap),("entries",toJson entries)]
  let main := (s.selfGrant.map (fun opts => main.setObjVal! "selfGrant" (toJson opts))).getD main
  let main := (s.settings.map (fun cfg => main.setObjVal! "settings" (settingsJson cfg))).getD main
  match s.memberships with
  | some g => main.setObjVal! "memberships" (graphJson g)
  | none => main

end SQLean.RoleContract
