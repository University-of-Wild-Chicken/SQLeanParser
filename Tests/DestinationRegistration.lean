import SQLean.DestinationRegistration

namespace SQLean.Tests.DestinationRegistration
open SQLean SQLean.DestinationRegistration
open Lean (Json toJson)

private def names (occupied canCreate rowType : Bool) : TableNamespace.State :=
  ⟨"public",["pg_catalog","public"],["pg_catalog","public"],
   if canCreate then ["public"] else [], if occupied then [("public","dst")] else [],
   if occupied && rowType then [("public","dst")] else []⟩

private def roles : SchemaContract.Context :=
  ⟨["owner"],"owner","owner",true,[],[⟨"public","owner"⟩,⟨"pg_catalog","owner"⟩]⟩

private def site : PreparedMaterialization.Site :=
  ⟨"db",[],none,true,1663,1663,1663,[⟨"pg_default",1663,true⟩],
   [("heap",true),("btree",false)],"heap",none⟩

private def input (hit create rowType : Bool) : String :=
  let context := Json.mkObj [("roles",toJson roles.roles),("currentUser",toJson roles.currentUser),
    ("sessionUser",toJson roles.sessionUser),("namespaces",SchemaContract.namespacesJson roles.namespaces),
    ("databaseCreate",toJson true),("settableRoles",.arr #[])]
  (Json.mkObj [("schemaState",context),("tables",.arr #[]),("tableNamespace",toJson (names hit create rowType)),
    ("executeIntoState",toJson site)]).compress

private def result (sql : String) (hit := false) (create := true) (rowType := true) : Option String := do
  let parsed ← (Advanced.parse sql).toOption
  let cert ← check? (input hit create rowType) parsed (fun _ => .null)
  if let some error := cert.issue then return error.code
  return if cert.output.isEmpty then "unchanged" else "created"

#guard result "CREATE TABLE dst AS SELECT 1 AS n" == some "created"
#guard result "CREATE MATERIALIZED VIEW dst AS SELECT WITH NO DATA" == some "created"
#guard result "CREATE TABLE dst AS EXECUTE p" == some "postgresql.26000"
#guard result "CREATE TABLE dst AS EXECUTE p" true == some "postgresql.42P07"
#guard result "CREATE TABLE IF NOT EXISTS dst AS EXECUTE p" true == some "unchanged"
#guard result "CREATE TABLE dst (x) AS SELECT" false false == some "postgresql.42601"
#guard result "CREATE TABLE dst ON COMMIT DROP AS SELECT" false false == some "postgresql.42P16"
#guard result "CREATE TABLE dst USING missing AS SELECT" false false == some "postgresql.42501"
#guard result "CREATE TABLE dst USING btree AS SELECT" == some "postgresql.55000"
#guard result "CREATE TABLE dst TABLESPACE missing AS SELECT" == some "postgresql.42704"
#guard result "EXPLAIN CREATE TABLE dst USING missing AS SELECT" == some "unchanged"
#guard result "EXPLAIN ANALYZE CREATE TABLE dst USING missing AS SELECT" == some "postgresql.42704"
#guard result "CREATE TABLE dst AS SELECT 1 FROM omitted" == some "postgresql.42P01"
#guard result "CREATE TEMP TABLE dst AS SELECT" == none
#guard result "REFRESH MATERIALIZED VIEW dst" == some "postgresql.42P01"
#guard result "REFRESH MATERIALIZED VIEW dst" true == none
#guard result "REFRESH MATERIALIZED VIEW dst" true (rowType := false) == some "postgresql.42809"

example (e : Inventory) (id : Address) : DestinationLookup.Agrees e.ns id (project e id.name) :=
  occupancy e id

example (e : Inventory) (id : Address) :
    (project e id.name).types.contains (MaterializationContract.arrayId id) =
      e.ns.types.contains (id.schema,"_" ++ id.name) := array_type e id

example : ¬ PreparedContract.ArgumentsValid p cat [.setToDefault] ds := by
  intro args
  exact args.no_default (by simp)

end SQLean.Tests.DestinationRegistration
