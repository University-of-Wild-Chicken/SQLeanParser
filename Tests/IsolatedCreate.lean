import SQLean.DDLContract.IsolatedCreate
import SQLean.AdvancedParser

namespace SQLean.Tests.IsolatedCreate
open Advanced DDLContract.IsolatedCreate

private def empty := "{\"tables\":[]}"
private def known := "{\"tables\":[{\"name\":\"t_pkey\",\"columns\":[{\"name\":\"id\",\"type\":\"int\"}]}]}"
private def unnamed := "{\"tables\":[{\"name\":\"x\",\"columns\":[{\"name\":\"id\",\"type\":\"int\"}],\"primaryKey\":[\"id\"]}]}"

private def added? (source sql : String) : Option CatalogTable := do
  let .ok (.createTable c) := parse sql | none
  let r ← check? source c
  return project r.proof.added

private def keys := "CREATE TABLE t(a int, b text, PRIMARY KEY(b,a), UNIQUE(a))"

#guard (added? empty keys).any fun t =>
  t.primaryKey == ["b","a"] && t.uniqueKeys == [["a"]] &&
    t.namedKeys == [("t_pkey",["b","a"]),("t_a_key",["a"])] &&
    t.columns.all (·.nullable == some false) && t.schema.isNone
#guard (added? known keys).any (·.namedKeys.contains ("t_pkey1",["b","a"]))
#guard (added? empty "CREATE TEMP TABLE t(a int4 UNIQUE, b bool) ON COMMIT DELETE ROWS").any fun t =>
  t.columns.map (·.type.name) == [.int,.bool] && t.columns.all (·.nullable == some true)
#guard (added? empty "CREATE UNLOGGED TABLE t()").isSome
#guard (added? unnamed keys).isNone
#guard (added? "{}" keys).isNone
#guard (added? "{\"tables\":[],\"rawModeVariables\":[\"x\"]}" keys).isNone
#guard (added? "{\"tables\":[],\"tableStorage\":{}}" keys).isNone
#guard (added? known "CREATE TABLE t_pkey(k int PRIMARY KEY)").isNone
#guard (added? empty "CREATE TEMP TABLE t(a serial PRIMARY KEY)").isNone
#guard (added? empty "CREATE TEMP TABLE t(a int DEFAULT 1)").isNone
#guard (added? empty "CREATE TABLE IF NOT EXISTS t(a int PRIMARY KEY)").isNone
#guard (added? empty "CREATE TABLE t(a int PRIMARY KEY) PARTITION BY LIST(a)").isNone
#guard (added? empty "CREATE TABLE t(a int UNIQUE DEFERRABLE)").isNone
#guard (added? empty "CREATE TABLE t(a int UNIQUE, PRIMARY KEY(a))").isNone
#guard (added? empty "CREATE TABLE t(a int PRIMARY KEY, b int PRIMARY KEY)").isNone
#guard (added? empty "CREATE TEMP TABLE t (LIKE other)").isNone

end SQLean.Tests.IsolatedCreate
