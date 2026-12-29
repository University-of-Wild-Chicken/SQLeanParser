import SQLean.SelectContract.ScopedLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.ScopedInputs
open Advanced SelectContract.ScopedLookup

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def required? (schema sql : String) (fuel := 32) : Option (String × List Name) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let result ← scan schema fuel [] (.query q)
  return (result.code,result.schema.toList ++ [result.name])

private def source (n : Name) := some ("select.missing_with_relation",[n])
private def call (n : Name) := some ("select.missing_call_relation",[n])

#guard required? empty "WITH a AS (SELECT 1) SELECT * FROM a,t" == source "t"
#guard required? empty "WITH a AS (TABLE t) SELECT 1" == source "t"
#guard required? empty "WITH RECURSIVE a AS (SELECT 1 UNION ALL SELECT x FROM t) TABLE a" == source "t"
#guard required? empty "WITH t AS (SELECT 1) SELECT * FROM public.t" ==
  some ("select.missing_with_relation",["public","t"])
#guard required? empty "WITH t AS (SELECT 1) SELECT 't'::regclass" ==
  some ("select.missing_with_regclass",["t"])
#guard required? empty "WITH t AS (SELECT 1) SELECT * FROM pg_partition_tree('t')" == call "t"
#guard required? empty "SELECT * FROM pg_partition_ancestors('t')" == call "t"
#guard required? empty "SELECT pg_catalog.nextval('t')" == call "t"
#guard required? empty "SELECT brin_summarize_range('t',1)" == call "t"
#guard required? empty "SELECT setval('t',1,false)" == call "t"
#guard required? empty "SELECT setval('public.t',1)" == some ("select.missing_call_relation",["public","t"])

#guard (required? empty "WITH t AS (SELECT 1) SELECT * FROM t").isNone
#guard (required? empty ("WITH " ++ String.ofList (List.replicate 64 'x') ++
  " AS (SELECT 1) TABLE " ++ String.ofList (List.replicate 63 'x'))).isNone
#guard (required? empty "WITH a AS (SELECT 1), b AS (SELECT * FROM a) SELECT * FROM b").isNone
#guard (required? empty "WITH a AS (SELECT 1) SELECT (WITH b AS (TABLE a) SELECT * FROM b)").isNone
#guard (required? empty "WITH RECURSIVE t(n) AS (VALUES (1) UNION ALL SELECT n+1 FROM t) TABLE t").isNone
#guard (required? present "WITH b AS (TABLE t) TABLE b").isNone
#guard (required? present "SELECT pg_catalog.nextval('t')").isNone
#guard (required? empty "SELECT nextval('missing')").isNone
#guard (required? empty "SELECT public.setval('t',1)").isNone
#guard (required? empty "SELECT setval('t','1')").isNone
#guard (required? empty "SELECT setval('t'::text,1)").isNone
#guard (required? empty "SELECT setval('1234',1)").isNone
#guard (required? empty "SELECT setval('pg_class',1)").isNone
#guard (required? empty "SELECT setval('pg_temp.t',1)").isNone
#guard (required? empty "SELECT setval('T',1)").isNone
#guard (required? empty "SELECT setval('t',1)" 2).isNone
#guard (required? "{\"tables\":[],\"extra\":true}" "SELECT setval('t',1)").isNone

private def writeTarget? (schema sql : String) : Option (List Name) := do
  let .withStatement cmd ← (Advanced.parse sql).toOption | none
  let r ← write? schema cmd
  return r.miss.schema.toList ++ [r.miss.name]

#guard writeTarget? empty "WITH t AS (DELETE FROM t) SELECT 1" == some ["t"]
#guard writeTarget? empty "WITH d AS (UPDATE app.t SET x=0) SELECT 1" == some ["app","t"]
#guard writeTarget? empty "WITH d AS (INSERT INTO t VALUES (1)) SELECT 1" == some ["t"]
#guard (writeTarget? present "WITH t AS (DELETE FROM t) SELECT 1").isNone

end SQLean.Tests.ScopedInputs
