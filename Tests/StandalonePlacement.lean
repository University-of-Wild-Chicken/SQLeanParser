import SQLean.DDLContract.StandalonePlacement
import SQLean.AdvancedParser

namespace SQLean.Tests.StandalonePlacement
open Advanced DDLContract.StandalonePlacement DDLContract.TableStorage

private def empty := "{\"tables\":[]}"

private def registered (sql : String) (catalog := empty) : Option (CatalogTable × Stored) := do
  let .ok (.createTable c) := parse sql | none
  let doc ← check? catalog c
  return (doc.proof.display,doc.proof.row)

private def fresh := "CREATE TABLE \"S 1\".sales(id bigserial PRIMARY KEY, n text)"
#guard (registered fresh).any fun (t,r) =>
  t.schema == some "S 1" && t.exposeUnqualified && r.id == ("S 1","sales") &&
  t.columns.all (·.defaultValue.isNone) && t.primaryKey == ["id"] &&
  r.properties.sequences.any (fun s => s.name == "sales_id_seq" && s.column == "id" && s.type == "bigint")
#guard (registered "CREATE TABLE t(id serial)").any fun (t,r) =>
  t.schema.isNone && t.columns.all (·.nullable == some false) &&
    r.properties.sequences.any (fun s => s.dependency == "a" && s.name == "t_id_seq")
#guard (registered "CREATE TABLE pg_temp.f(i integer PRIMARY KEY)").any fun (t,r) =>
  t.schema == some "pg_temp" && r.persistence == "t"
#guard (registered "CREATE UNLOGGED TABLE public.t(i int PRIMARY KEY)").any fun (t,r) =>
  t.schema == some "public" && r.persistence == "u"
#guard (registered "CREATE TABLE ext.t(i int PRIMARY KEY, j int REFERENCES t(i))").any fun (_,r) =>
  r.properties.constraints.any fun ct =>
    ct.definition == ["j"] && ct.foreignKey.any fun f =>
      f.target == ("ext","t") && f.referencedIndex == "t_pkey" && f.referencedColumns == ["i"]
#guard (registered "CREATE TABLE t(a text COMPRESSION pglz)").any fun (_,r) =>
  r.properties.attributes.any (fun attr => attr.column == "a" && attr.compression == some "p")
#guard (registered "CREATE TABLE t(i int CHECK(i > 0) NO INHERIT)").any fun (_,r) =>
  r.properties.constraints.any (fun ct => ct.kind == "c" && ct.noInherit)
#guard (registered "CREATE TABLE ext.t (a integer) PARTITION BY LIST(a)").any fun (_,r) =>
  r.properties.partition.any (fun (kind,ks) => kind == "list" && ks.map (·.attnum) == [1])
#guard (registered "CREATE TABLE z() WITHOUT OIDS").any fun (t,_) => t.columns.isEmpty
#guard (registered fresh "{}").isNone
#guard (registered fresh "{\"tables\":[],\"tableNamespace\":{}}").isNone
#guard (registered fresh "{\"tables\":[],\"rawModeVariables\":[\"x\"]}").isNone
#guard (registered fresh "{\"tables\":[{\"name\":\"other\",\"columns\":[]}]}").isNone
#guard (registered "CREATE TABLE pg_catalog.t(i int)").isNone
#guard (registered "CREATE TABLE information_schema.t(i int)").isNone
#guard (registered "CREATE TABLE pg_temp_1.t(i int)").isNone
#guard (registered "CREATE TEMP TABLE public.t(i int)").isNone
#guard (registered "CREATE UNLOGGED TABLE pg_temp.t(i int)").isNone
#guard (registered "CREATE TABLE ext.t(i ext.unknown_type)").isNone
#guard (registered "CREATE TABLE ext.t(i int DEFAULT nextval('missing'))").isNone
#guard (registered "CREATE TABLE ext.t(i int PRIMARY KEY, j int REFERENCES other.t(i))").isNone
#guard (registered "CREATE TABLE ext.t(i int UNIQUE DEFERRABLE, j int REFERENCES t(i))").isNone
#guard (registered "CREATE TABLE ext.t(i int PRIMARY KEY, j int REFERENCES t(missing))").isNone
#guard (registered "CREATE TABLE ext.t(i serial CONSTRAINT t_i_seq UNIQUE)").isNone
#guard (registered "CREATE TABLE ext.t(i text COMPRESSION lz4)").isNone
#guard (registered "CREATE TABLE IF NOT EXISTS ext.t(i serial)").isNone

end SQLean.Tests.StandalonePlacement
