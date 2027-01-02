import SQLean.SuppliedIdentityPlan

namespace SQLean.Tests.SuppliedIdentityPlan

private def table := r#"{"name":"items","columns":[{"name":"k","type":"int"}]}"#
private def helper := "create function public.passarg(i integer) returns integer as $$ begin return i; end; $$ language plpgsql immutable;"
private def schema (defs : List String) := "{\"tables\":[" ++ table ++
  r#"],"routineRegistry":{"searchPath":["public"],"definitions":"# ++ (Lean.toJson defs).compress ++ "}}"
private def catalog := schema [helper]
private def sql := "EXPLAIN (COSTS OFF) SELECT k FROM items, passarg(1) x WHERE x = k"

private def selected (input text : String) : Option (String × Nat × String) := do
  let .explain opts q ← (Advanced.parse text).toOption | none
  let c ← SQLean.SuppliedIdentityPlan.check? input opts q
  return (c.scan.name,c.scan.argument,c.scan.alias)

#guard selected catalog sql == some ("passarg",1,"x")
#guard selected catalog (sql.replace "passarg(1)" "LATERAL passarg(2147483647)") ==
  some ("passarg",2147483647,"x")
#guard selected catalog "EXPLAIN SELECT k,x FROM items FULL JOIN passarg(0) x ON k=x" ==
  some ("passarg",0,"x")
#guard selected catalog "EXPLAIN SELECT k,x.* FROM items, (SELECT *,random() FROM passarg(1) x) x WHERE x=k" ==
  some ("passarg",1,"x")
#guard selected catalog "EXPLAIN SELECT k FROM items, LATERAL passarg(2) x WHERE x IN (SELECT 17)" ==
  some ("passarg",2,"x")
#guard (selected (schema []) sql).isNone
#guard (selected (schema [helper,helper.replace "passarg" "other"]) sql).isNone
#guard (selected (catalog.replace "return i;" "return i/0;") sql).isNone
#guard (selected (catalog.replace "immutable" "stable") sql).isNone
#guard (selected (catalog.replace "public.passarg" "other.passarg") sql).isNone
#guard (selected (catalog.replace "i integer" "found integer" |>.replace "return i;" "return found;") sql).isNone
#guard (selected catalog (sql.replace "COSTS OFF" "ANALYZE")).isNone
#guard (selected catalog (sql.replace "passarg(1)" "passarg(2147483648)")).isNone
#guard (selected catalog (sql.replace "passarg(1)" "passarg(items.k)")).isNone
#guard (selected catalog (sql.replace "passarg(1)" "passarg(1) WITH ORDINALITY")).isNone
#guard (selected catalog (sql.replace "x = k" "x = missing")).isNone

end SQLean.Tests.SuppliedIdentityPlan
