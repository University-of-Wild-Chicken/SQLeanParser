import SQLean.RoutineContract.TableCalls
import SQLean.RoutineContract.StockCall
import SQLean.SchemaJson

namespace SQLean.Tests.PolymorphicTableCalls
open Advanced RoutineContract
open Lean (Json toJson)

private def doc (src sql : String) (tables : Json := .arr #[]) :=
  Json.mkObj [("tables",tables),("routineNamedCall",toJson sql),
    ("routineRegistry",Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson [src])])]

private def identity := "CREATE FUNCTION public.f(anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"

private def table (sql : String) (definition := identity) (stock := false) : Option String := do
  let .ok (.routine r) := Advanced.parse definition | none
  let tables ← (Json.parse
    r#"[{"name":"t","schema":"public","exposeUnqualified":true,
        "columns":[{"name":"a","type":"integer","nullable":false},{"name":"b","type":"text","nullable":true}],
        "columnCollations":[{"column":"b","collation":"C"}]}]"#).toOption
  let ctx := doc definition sql (if stock then .arr #[] else tables)
  let catalog ← (Advanced.decodeCatalogJson ctx.compress).toOption
  let c ← TableCalls.check? .basicV37 catalog r ctx sql
  if let some code := c.decision.issue then return code
  let .valid spec keys _ _ := c.decision | none
  return spec.result.name ++ "/" ++ UnknownArguments.label spec.result.type.base ++ "/" ++
    (spec.result.collation.map CollationId.label).getD "-" ++ "/" ++ toString keys

#guard table "SELECT a,f(b) FROM t ORDER BY 2" == some "f/text/C/[2]"
#guard table "SELECT f(t.a) AS k,b FROM public.t ORDER BY k,2 DESC" == some "k/integer/-/[1, 2]"
#guard table "SELECT a,public.f(b),a FROM t ORDER BY 3" == some "f/text/C/[3]"
#guard table "SELECT f(a,b) FROM t" == some "42883"
#guard table "SELECT f(b) FROM t ORDER BY 0" == some "42P10"
#guard table "SELECT f(b) FROM t ORDER BY 2" == some "42P10"
#guard table "SELECT f(missing) FROM t" == none
#guard table "SELECT f(other(a)) FROM t" == none
#guard table "SELECT f(a) FROM t LIMIT 0" == none
#guard table "SELECT f(a) FROM t WHERE false" == none
#guard table "SELECT f(a),f(b) FROM t" == none
#guard table "SELECT f(a) FROM t ORDER BY no_such_key" == none
#guard table "SELECT f(a) FROM t; SELECT 1" == none

private def head := "CREATE FUNCTION public.f(anyarray) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1[1]'"
private def arrayId := "CREATE FUNCTION public.f(anyarray) RETURNS anyarray LANGUAGE SQL AS 'SELECT $1'"
#guard table "SELECT f(stavalues1) FROM pg_statistic" head true == some "42804"
#guard table "SELECT f(attmissingval) FROM pg_catalog.pg_attribute" arrayId true == some "42P13"
#guard table "SELECT f(a) FROM t" head == some "42883"

private def concatSql := "CREATE FUNCTION public.concat(text, VARIADIC anyarray) RETURNS text LANGUAGE SQL AS 'SELECT array_to_string($2,$1)'"
private def pick (sql : String) (src := concatSql) : Option String := do
  let .ok (.routine r) := Advanced.parse src | none
  let c ← StockCall.check? r (doc src sql) sql
  return c.chosen.label

#guard pick "SELECT concat('|',1,2)" == some "string-category"
#guard pick "SELECT concat('|'::text,1,2)" == some "exact-text"
#guard pick "SELECT concat('|',VARIADIC ARRAY[1,2])" == some "explicit-array"
#guard pick "SELECT concat(1,2)" == none
#guard pick "SELECT concat('|',1,true)" == none
#guard pick "SELECT pg_typeof(f(1))" identity == some "pg_typeof"
#guard pick "SELECT pg_typeof(f(a))" identity == none

example (d : StockCall.Checked r ctx sql) :
    d.decision.issue = none ∧ d.decision.conversions = true := d.admitted

end SQLean.Tests.PolymorphicTableCalls
