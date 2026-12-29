import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.MergeFieldContract.Checker

namespace SQLean.Tests.MergeFieldTargets
open Advanced MergeFieldContract

example (input : request? stmt = some r) (found : resolve tables r.table r.schema = some table)
    (bad : leaves (tables ++ rows) table r = .error issue) :
    ¬ Nonempty (Certificate p tables rows ps stmt) := blocked input found bad

example (c : Certificate p tables rows ps stmt) : c.request.values.length = c.columns.length :=
  c.width

private def head := "MERGE INTO demo USING src ON false WHEN NOT MATCHED THEN INSERT "
private def arm (sql : String) : Option MergeAction := do
  let .ok (.merge m) := Advanced.parse (head ++ sql) | none
  let .ok (.merge replay) := Advanced.parse (Advanced.renderPostgres (.merge m)) | none
  guard (m == replay)
  let [branch] := m.clauses | none
  guard (!branch.action.matched)
  return branch.action

#guard arm "(a[1].x) VALUES (3)" ==
  some (.insertFields [⟨"a",[.subscripts [.index (.literal (.int 1))],.field "x"]⟩] [.literal (.int 3)] none)
#guard (arm "(a[1].nums[2], id) OVERRIDING USER VALUE VALUES (3, 4)").any fun a =>
  a matches .insertFields [⟨"a",[.subscripts _,.field "nums",.subscripts _]⟩,⟨"id",[]⟩] _ (some .user)
#guard (arm "(a[1]) VALUES (3)").any fun a => a matches .insertTargets ..
#guard (arm "(id) VALUES (3)").any fun a => a matches .insert ..
#guard (arm "DEFAULT VALUES").any fun a => a matches .insertDefaults

private def cell : CatalogTable := {name := "cell", schema := some "public", columns := [
  {name := "x", type := ⟨.int,[]⟩}, {name := "nums", type := ⟨.array .int,[]⟩}]}

private def tables : Catalog := [
  {name := "demo", columns := [
    {name := "c", type := ⟨.named none "cell",[]⟩},
    {name := "a", type := ⟨.array (.named none "cell"),[]⟩},
    {name := "id", type := ⟨.int,[]⟩}]},
  {name := "src", columns := [{name := "n", type := ⟨.int,[]⟩}]}]

private def verdict (sql : String) (rows : Catalog := [cell]) : String := Id.run do
  let .ok stmt := Advanced.parse (head ++ sql) | return "parse"
  match MergeFieldContract.check .basicV37 tables rows [] stmt 96 with
  | .ok _ => return "valid"
  | .error (.invalid d) => return d.code
  | .error (.unsupported d) => return "unsupported." ++ d.code
  | .error (.inconclusive _) => return "inconclusive"

#guard verdict "(c.x) VALUES (3)" == "valid"
#guard verdict "(a[src.n].nums[2], id) VALUES (src.n, 1)" == "valid"
#guard verdict "(c.x,c.nums[1:2]) VALUES (4,ARRAY[5,6])" == "valid"
#guard verdict "(c.x) VALUES (3)" [] == "unsupported.merge_field_descriptor"
#guard verdict "(c.z) VALUES (3)" == "postgresql.42703"
#guard verdict "(a[1:2].x) VALUES (3)" == "postgresql.42804"
#guard verdict "(id.x) VALUES (3)" == "postgresql.42804"
#guard verdict "(c.x,c) VALUES (3,NULL)" == "postgresql.42701"
#guard verdict "(c.x) VALUES (DEFAULT)" == "postgresql.0A000"
#guard verdict "(c.x,id) VALUES (3)" == "postgresql.42601"
#guard verdict "(a[demo.id].x) VALUES (3)" == "relation_reference"

end SQLean.Tests.MergeFieldTargets
