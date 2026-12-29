import SQLean.DDLContract.IsolatedRegistration
import SQLean.AdvancedParser

namespace SQLean.Tests.IsolatedRegistration
open Advanced DDLContract.IsolatedRegistration DDLContract.TableStorage

private def empty := "{\"tables\":[]}"

private def added? (sql : String) (catalog := empty) : Option (CatalogTable × Stored) := do
  let .ok (.createTable c) := parse sql | none
  let registration ← check? catalog c
  return (registration.proof.display,registration.proof.row)

private def setup := "CREATE TABLE t(a serial PRIMARY KEY, b int DEFAULT 4)"
#guard (added? setup).any fun (t,r) =>
  t.primaryKey == ["a"] && t.columns.map (·.defaultValue.isSome) == [false,true] &&
  t.schema.isNone && labels t r.properties == ["t_a_seq","t","t_pkey"] &&
  r.properties.sequences.any (fun s => s.column == "a" && s.dependency == "a" && s.type == "integer")
#guard (added? "CREATE TEMP TABLE t(i bigint GENERATED ALWAYS AS IDENTITY (START WITH 17 INCREMENT BY 3)) ON COMMIT DROP").any fun (_,r) =>
  r.persistence == "t" && r.onCommit == some "drop" &&
    r.properties.sequences.any (fun s => s.dependency == "i" && s.start == 17 && s.increment == 3) &&
    r.properties.attributes.any (fun a => a.column == "i" && a.identity == some "a")
#guard (added? "CREATE TABLE t(i int, j text, PRIMARY KEY(i,j)) PARTITION BY RANGE(i,j)").any fun (t,r) =>
  t.namedKeys == [("t_pkey",["i","j"])] &&
  r.properties.partition.any (fun (kind,keys) => kind == "range" && keys.map (·.attnum) == [1,2])
#guard (added? "CREATE TABLE t(i int) PARTITION BY HASH((i+1))").any fun (t,r) =>
  t.namedKeys.isEmpty && r.properties.partition.any fun (kind,keys) =>
    kind == "hash" && keys.any (fun k => k.attnum == 0 && !k.expression.isEmpty)
#guard (added? "CREATE TABLE t(i int, j int GENERATED ALWAYS AS (i*2) STORED) PARTITION BY LIST(i)").any fun (_,r) =>
  r.properties.attributes.any (fun a => a.generated == ["int4","*","var","1","int","2"])
#guard (added? setup "{}").isNone
#guard (added? setup "{\"tables\":[],\"tableStorage\":{}}").isNone
#guard (added? setup "{\"tables\":[],\"tableNamespace\":{}}").isNone
#guard (added? setup "{\"tables\":[],\"rawModeVariables\":[\"x\"]}").isNone
#guard (added? setup "{\"tables\":[{\"name\":\"t_a_seq\",\"columns\":[]}]}").isNone
#guard (added? "CREATE TABLE t(i int, j int, UNIQUE(i)) PARTITION BY HASH(j)").isNone
#guard (added? "CREATE TABLE t(i int PRIMARY KEY) PARTITION BY LIST((i+1))").isNone
#guard (added? "CREATE TABLE t(i int, j int GENERATED ALWAYS AS (i*2) STORED) PARTITION BY LIST(j)").isNone
#guard (added? "CREATE TABLE t(i text GENERATED ALWAYS AS IDENTITY)").isNone
#guard (added? "CREATE TABLE t(i int GENERATED ALWAYS AS IDENTITY (INCREMENT 0))").isNone
#guard (added? "CREATE TABLE t(i int DEFAULT 'bad')").isNone
#guard (added? "CREATE TABLE t(i serial CONSTRAINT t_i_seq UNIQUE)").isNone
#guard (added? "CREATE TABLE t(i int CONSTRAINT d CHECK (i > 0), j int CONSTRAINT d UNIQUE)").isNone
#guard (added? "CREATE TABLE public.t(i serial)").isNone
#guard (added? "CREATE TABLE t(i int DEFAULT 1, LIKE parent)").isNone
#guard (added? "CREATE TABLE t(i int DEFAULT 1) INHERITS(parent)").isNone
#guard (added? "CREATE TABLE IF NOT EXISTS t(i serial)").isNone

end SQLean.Tests.IsolatedRegistration
