import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.CopyContract.FieldChecker
import SQLean.CopyContract.TargetLookup

namespace SQLean.Tests.CopyMutationTargets
open Advanced CopyContract

example (c : Field.Certificate p ts rows s cmd) :
    c.request.values.length = c.leaves.length ∧ feasible cmd = true := ⟨c.width,c.feasible⟩

example (h : Required.Subject (.mutation tree) ts) (id : writeName tree = some (n,ns)) :
    Required.Binds n ns ts := Required.written id h

example {cmd : CopyCommand} (lookup : ClosedAlter.Lookup source n) (covered : TargetLookup.Covers lookup.tables ts ns)
    (subject : Field.written? cmd.subject = some tree) (path : writeName tree = some (n,ns)) :
    ¬ Nonempty (Field.Certificate p ts rows s cmd) := TargetLookup.noField lookup covered subject path

private def transfer (body : String) : Option CopyCommand := do
  let .ok (.copyCommand cmd) := Advanced.parse ("COPY (" ++ body ++ ") TO STDOUT") | none
  let .ok (.copyCommand replay) := Advanced.parse (Advanced.renderPostgres (.copyCommand cmd)) | none
  guard (cmd == replay)
  return cmd

private def pair := " SET (c.x, a[1].x) = (SELECT 2,3) RETURNING (c).x, (a[1]).x"
private def withConflict :=
  "WITH v(i) AS (VALUES (1)) INSERT INTO dst(id) SELECT i FROM v WHERE true ON CONFLICT(id) DO UPDATE"
#guard (transfer ("UPDATE dst" ++ pair)).any fun c => c.subject matches .mutation
  (.update _ [.multiple [⟨"c",[.field "x"]⟩,⟨"a",[.subscripts _,.field "x"]⟩] (.scalarQuery _)] none none _)
#guard (transfer (withConflict ++ pair)).any fun c =>
  c.subject matches .mutation (.common false [_] (.insert _))
#guard (transfer "UPDATE dst SET (id,c.x) = ROW(2,3)").any (fun c => !feasible c)
#guard (transfer "UPDATE dst SET id=1 RETURNING id").any (fun c => c.subject matches .statement (.update _))
#guard (transfer "SELECT 1 INTO t").any (fun c => c.subject matches .selectInto ..)

private def cell : CatalogTable := {name := "cell", schema := some "public", columns := [
  {name := "x", type := ⟨.int,[]⟩}]}

private def tables : Catalog := [
  {name := "dst", schema := some "public", primaryKey := ["id"], columns := [
    {name := "id", type := ⟨.int,[]⟩, nullable := some false},
    {name := "c", type := ⟨.named none "cell",[]⟩},
    {name := "a", type := ⟨.array (.named none "cell"),[]⟩}]}]

private def privileges : State :=
  let names := ["id","c","a"]
  ⟨"postgres",false,false,false,[⟨"public","dst",[],names,names,names,true,false,false⟩],none⟩

private def verdict (body : String) (rows : Catalog := [cell]) : String := Id.run do
  let some cmd := transfer body | return "parse"
  match Field.check .basicV37 tables rows privileges cmd 96 with
  | .ok c => return String.intercalate "," (c.columns.map (·.name))
  | .error (.invalid d) => return d.code
  | .error (.unsupported d) => return d.code
  | .error _ => return "fuel"

#guard verdict ("UPDATE dst" ++ pair) == "x,x"
#guard verdict (withConflict ++ pair) == "x,x"
#guard verdict (withConflict ++ " SET c=ROW(2), a=ARRAY[ROW(3)::cell] RETURNING (c).x,(a[1]).x") == "x,x"
#guard verdict "INSERT INTO dst(id,c.x,a[1].x) VALUES(2,3,4) RETURNING (c).x AS lhs,(a[1]).x AS rhs" == "lhs,rhs"
#guard verdict ("UPDATE dst" ++ pair) [] == "merge_field_descriptor"
#guard verdict "UPDATE dst SET c.missing=2 RETURNING id" == "postgresql.42703"
#guard verdict "UPDATE dst SET (c.x,id)=ROW(2) RETURNING id" == "postgresql.42601"
#guard verdict "UPDATE dst SET c.x=id RETURNING id" == "copy.field_scope"

end SQLean.Tests.CopyMutationTargets
