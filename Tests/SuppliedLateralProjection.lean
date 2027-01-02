import SQLean.SuppliedLateralProjection

namespace SQLean.Tests.SuppliedLateralProjection
open SQLean.SuppliedLateralProjection

private def table := r#"{"name":"int8_tbl","columns":[{"name":"q1","type":"bigint"},{"name":"q2","type":"bigint"}]}"#
private def helper := "create function public.extractq2(t int8_tbl) returns int8 language sql immutable as 'select t.q2'"
private def offset := "create function public.wrap(t int8_tbl) returns table(ret1 int8) language sql immutable as 'select extractq2(t) offset 0'"
private def plain := offset.replace "wrap" "direct_wrap" |>.replace " offset 0" ""
private def schema (defs : List String) : String := "{\"tables\":[" ++ table ++
  r#"],"routineRegistry":{"searchPath":["public"],"definitions":"# ++ (Lean.toJson defs).compress ++ "}}"
private def catalog := schema [plain,helper,offset]
private def sql := "select x from int8_tbl, wrap(int8_tbl) f(x)"
private def direct := sql.replace "wrap" "extractq2"

private def projection (input text : String) : Option (String × String × String × Bool) := do
  let .query q ← (Advanced.parse text).toOption | none
  let c ← check? input q
  guard (c.output.type.base == .int64 && c.output.type.nullable && c.output.collation.isNone)
  return (c.selected.name,c.inventory.context.field,c.output.name,c.scan.lateral)

private def explains (input text : String) : Bool := Id.run do
  let some (.explain opts q) := (Advanced.parse text).toOption | return false
  return (plan? input opts q).isSome

#guard projection (schema [helper]) direct == some ("extractq2","q2","x",false)
#guard projection catalog sql == some ("wrap","q2","x",false)
#guard projection (schema [helper,plain]) (sql.replace "wrap" "direct_wrap") ==
  some ("direct_wrap","q2","x",false)
#guard projection (catalog.replace "t.q2" "t.q1") (sql.replace ", wrap" ", lateral wrap") ==
  some ("wrap","q1","x",true)
#guard projection catalog "select v from int8_tbl, wrap(int8_tbl) as g(v)" == some ("wrap","q2","v",false)
#guard explains catalog ("explain (verbose, costs off) " ++ sql)
#guard !explains catalog ("explain analyze " ++ sql)
#guard (projection (schema []) sql).isNone
#guard (projection (schema [helper]) sql).isNone
#guard (projection (schema [offset]) sql).isNone
#guard (projection (schema [helper,offset,offset]) sql).isNone
#guard (projection (catalog.replace "t.q2" "t.q2 + 1") sql).isNone
#guard (projection (catalog.replace "ret1 int8" "ret1 text") sql).isNone
#guard (projection (catalog.replace "offset 0" "offset 1") sql).isNone
#guard (projection (catalog.replace "immutable" "volatile") sql).isNone
#guard (projection (catalog.replace "q1" "x") sql).isNone
#guard (projection (catalog.replace "q1" "int8_tbl") sql).isNone
#guard (projection catalog (sql.replace "f(x)" "int8_tbl(x)")).isNone
#guard (projection catalog (sql.replace "f(x)" "f(y)")).isNone
#guard (projection catalog (sql.replace "wrap(int8_tbl)" "wrap(q1)")).isNone
#guard (projection catalog (sql.replace "f(x)" "with ordinality f(x)")).isNone
#guard (projection catalog (sql ++ " order by x")).isNone
#guard (projection catalog (sql ++ " where q1 > 0")).isNone

end SQLean.Tests.SuppliedLateralProjection
