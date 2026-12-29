import SQLean.RoutineContract.HelperCalls
import SQLean.SchemaJson

namespace SQLean.Tests.PolymorphicHelperCalls
open Advanced RoutineContract HelperCalls
open Lean (Json toJson)

private def target := "CREATE FUNCTION public.f(anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
private def same := "CREATE FUNCTION public.g(int) RETURNS int LANGUAGE SQL AS 'SELECT $1 + 1'"
private def list := "CREATE FUNCTION public.g() RETURNS int[] LANGUAGE SQL AS 'SELECT ARRAY[42]'"
private def expand := "CREATE FUNCTION public.unnest(anyarray) RETURNS SETOF anyelement LANGUAGE SQL AS 'SELECT $1[1]'"

private def check (sql : String) (defs : List String) (src := target) (first := false) :
    Option String := do
  let .ok (.routine r) := Advanced.parse src | none
  let path := if first then ["public","pg_catalog"] else ["public"]
  let registry := Json.mkObj [("searchPath",toJson path),("definitions",toJson (defs ++ [src]))]
  let tables ← (Json.parse r#"[{"name":"t","schema":"public","exposeUnqualified":true,
      "columns":[{"name":"a","type":"integer","nullable":true},{"name":"b","type":"text","nullable":false}]}]"#).toOption
  let ctx := Json.mkObj [("tables",tables),("routineRegistry",registry),("routineNamedCall",toJson sql)]
  let catalog ← (Advanced.decodeCatalogJson ctx.compress).toOption
  let c ← HelperCalls.check? .basicV37 catalog r ctx sql
  return c.decision.issue.getD "00000"

#guard check "SELECT f(g(a)) FROM t" [same] == some "00000"
#guard check "SELECT f(g(a)) FROM t" [] == some "42883"
#guard check "SELECT f(g(a)) FROM t" [same,same] == none
#guard check "SELECT f(g(b)) FROM t" [same] == some "42883"
#guard check "SELECT f(g(a)) FROM t ORDER BY 2" [same] == some "42P10"
#guard check "SELECT f(g(z)) FROM t" [] == none
#guard check "SELECT f(other.g(a)) FROM t" [same] == none
#guard check "SELECT * FROM public.unnest(g()) ORDER BY 1" [list] expand == some "00000"
#guard check "SELECT * FROM unnest(g()) ORDER BY 1" [list] expand == none
#guard check "SELECT * FROM unnest(g()) ORDER BY 1" [list] expand true == some "00000"
#guard check "SELECT * FROM unnest(g()) ORDER BY 2" [list] expand true == some "42P10"

end SQLean.Tests.PolymorphicHelperCalls
