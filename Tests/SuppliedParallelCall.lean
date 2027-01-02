import SQLean.SuppliedParallelCall

namespace SQLean.Tests.SuppliedParallelCall
open SQLean.SuppliedParallelCall

private def schema (defs : List String) : String :=
  r#"{"tables":[{"name":"items","columns":[{"name":"k","type":"int","nullable":true},{"name":"n","type":"bigint"},{"name":"tag","type":"name"}]}],"routineRegistry":{"searchPath":["public"],"definitions":"# ++
  (Lean.toJson defs).compress ++ "}}"
private def helper := "create function public.getint(int) returns int as 'begin return $1; end' language plpgsql parallel restricted"
private def named := "create or replace function public.getint(a int) returns int as 'begin return a; end' language plpgsql parallel unsafe"
private def add := (named.replace "return a;" "return a + 10;").replace "unsafe" "safe"
private def grouped := "select sum(getint(k)) from items group by getint(k)"
private def project := "select getint(k) from items where tag = 'GRAAAA' order by 1"
private def distinctCall := "select distinct getint(1) from items"
private def both := "select k, getint(k) from items where k<100 order by k"

private def run (defs : List String) (sql : String) : Option (String × String × Option Nat × List String) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← check? (schema defs) q
  return (c.site.kind.label,c.definition.safety,c.definition.addend,c.descriptor.output.map (·.name))

private def plan (f text : String) : Bool := Id.run do
  let some (.explain opts q) := (Advanced.parse text).toOption | return false
  return (plan? (schema [f]) opts q).isSome

#guard run [named] distinctCall == some ("distinct","unsafe",none,["getint"])
#guard run [named.replace "unsafe" "safe"] distinctCall == some ("distinct","safe",none,["getint"])
#guard run [helper] project == some ("projection","restricted",none,["getint"])
#guard run [helper] grouped == some ("grouped-sum","restricted",none,["sum"])
#guard run [add] both == some ("projection","safe",some 10,["k","getint"])
#guard run [add.replace "+ 10" "+ 0"] (both.replace "int(k)" "int(k) as z") ==
  some ("projection","safe",some 0,["k","z"])
#guard plan helper ("explain (costs off) " ++ grouped)
#guard plan named ("explain (verbose,costs off) " ++ distinctCall)
#guard !plan helper ("explain analyze " ++ project)
#guard (run [] grouped).isNone
#guard (run [helper,named] project).isNone
#guard (run [helper.replace "public." "other."] project).isNone
#guard (run [helper.replace "getint(int)" "getint(bigint)"] project).isNone
#guard (run [helper.replace "returns int" "returns bigint"] project).isNone
#guard (run [helper.replace "$1" "$2"] grouped).isNone
#guard (run [named.replace "return a;" "return found;"] distinctCall).isNone
#guard (run [helper.replace "return $1;" "return 1;"] project).isNone
#guard (run [helper.replace "parallel restricted" "immutable"] project).isNone
#guard (run [add.replace "10" "2147483648"] both).isNone
#guard (run [named] (distinctCall.replace "(1)" "(2147483648)")).isNone
#guard (run [helper] (grouped.replace "group by getint(k)" "group by k")).isNone
#guard (run [helper] (project.replace "getint(k)" "getint(n)")).isNone
#guard (run [helper] (project.replace "getint(k)" "getint(getint(k))")).isNone
#guard (run [helper] (project.replace "tag =" "missing =")).isNone
#guard (run [helper] "select k, getint(k) as k from items order by k").isNone
#guard (run [helper.replace "getint" "k"] "select k, k(k) from items order by k").isNone

end SQLean.Tests.SuppliedParallelCall
