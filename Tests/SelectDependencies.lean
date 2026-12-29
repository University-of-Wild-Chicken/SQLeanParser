import SQLean.SelectContract.DependencyLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.SelectDependencies
open Advanced SelectContract.DependencyLookup

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def required? (schema sql : String) (fuel := 32) : Option (String × List Name) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let result ← scan schema fuel (.query q)
  return (result.code,result.schema.toList ++ [result.name])

private def table (n : Name) := some ("select.missing_relation",[n])
private def cast (n : Name) := some ("select.missing_regclass",[n])

#guard required? empty "SELECT f(x) FROM t" == table "t"
#guard required? empty "SELECT f((SELECT x FROM t))" == table "t"
#guard required? empty "SELECT f(a => (SELECT x FROM t))" == table "t"
#guard required? empty "SELECT * FROM unnest(ARRAY(SELECT x FROM t))" == table "t"
#guard required? empty "SELECT * FROM (VALUES(1)) a(x), LATERAL (SELECT x FROM t) b" == table "t"
#guard required? empty "SELECT * FROM (SELECT x FROM t)" == table "t"
#guard required? empty "SELECT 1 WHERE EXISTS (TABLE t)" == table "t"
#guard required? empty "SELECT 5 IN (SELECT x FROM t)" == table "t"
#guard required? empty "SELECT 5 = ANY (SELECT x FROM t)" == table "t"
#guard required? empty "SELECT rank() OVER w FROM t WINDOW w AS (ORDER BY x)" == table "t"
#guard required? empty "SELECT * FROM t TABLESAMPLE SYSTEM (10)" == table "t"
#guard required? present "TABLE t UNION ALL TABLE u" == table "u"
#guard required? present "SELECT 1 FROM t JOIN u USING (x)" == table "u"
#guard required? empty "SELECT * FROM ONLY a.t" == some ("select.missing_relation",["a","t"])

#guard required? empty "SELECT 't'::regclass" == cast "t"
#guard required? empty "SELECT f(('t'::regclass)::oid)" == cast "t"
#guard required? empty "SELECT 1 WHERE false AND 't'::regclass IS NULL" == cast "t"
#guard required? empty "SELECT * FROM pg_class WHERE oid IN ('pg_class'::regclass, 't'::regclass)" == cast "t"
#guard required? empty "VALUES (1), ('t'::regclass::int)" == cast "t"
#guard required? empty "SELECT 'a.t'::pg_catalog.regclass" == some ("select.missing_regclass",["a","t"])

#guard (required? present "SELECT 't'::regclass").isNone
#guard (required? present "SELECT f(x) FROM t").isNone
#guard (required? empty "WITH t AS (SELECT 1) SELECT * FROM t").isNone
#guard (required? empty "SELECT (WITH t AS (SELECT 1) SELECT * FROM t)").isNone
#guard (required? empty "SELECT 'pg_catalog.pg_class'::regclass").isNone
#guard (required? empty "TABLE postgres.public.t").isNone
#guard (required? empty "SELECT * FROM pg_temp.t").isNone
#guard (required? empty "SELECT 'a.b.t'::regclass").isNone
#guard (required? empty "SELECT '1234'::regclass").isNone
#guard (required? empty "SELECT 'T'::regclass").isNone
#guard (required? empty "SELECT 't'::text::regclass").isNone
#guard (required? empty "SELECT 't'::app.regclass").isNone
#guard (required? empty "SELECT 't'::regclass[]").isNone
#guard (required? empty "SELECT 't'::regclass" 1).isNone
#guard (required? "{\"tables\":[],\"extra\":true}" "SELECT 't'::regclass").isNone

end SQLean.Tests.SelectDependencies
