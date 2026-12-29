import SQLean.PLScopedDestinations.Checker
import SQLean.AdvancedParser
import SQLean.PLpgSQL.Portal

namespace SQLean.Tests.PLScopedDestinations
open Advanced SQLean.PLScopedDestinations

private def source (step : String) := "CREATE FUNCTION scope_test() RETURNS TABLE (a int, b int) "
  ++ "LANGUAGE plpgsql AS $$ <<top>> DECLARE x int; r record; BEGIN SELECT 1 AS u INTO r; "
  ++ "DECLARE x int; r record; BEGIN SELECT 2 AS v INTO r; " ++ step
  ++ " RETURN QUERY SELECT top.r.u, r.v; END; END top $$"

private def classify (step : String) : Option (String × List Place) := do
  let stmt ← (Advanced.parse (source step)).toOption
  let d ← check? .basicV37 [] stmt
  return ((d.issue.map (·.code)).getD "accepted", d.plan.writes.map Binding.slot)

#guard classify "SELECT 1,2 INTO top.r.u,r.v;" ==
  some ("accepted",[⟨.enclosing,some "u"⟩,⟨.inner,some "v"⟩])
#guard classify "SELECT 1,2 INTO r.v,top.r.u;" ==
  some ("accepted",[⟨.inner,some "v"⟩,⟨.enclosing,some "u"⟩])
#guard classify "SELECT 2 INTO top.r.v;" == some ("postgresql.42703",[⟨.enclosing,some "v"⟩])
#guard classify "SELECT 2 INTO r.u;" == some ("postgresql.42703",[⟨.inner,some "u"⟩])
#guard classify "EXECUTE 'SELECT $1' INTO top.x USING 4;" == some ("accepted",[⟨.enclosing,none⟩])
#guard classify "GET CURRENT DIAGNOSTICS wrong.r.v = ROW_COUNT;" == none
#guard classify "SELECT 1 INTO wrong.r.u;" == none
#guard classify "SELECT 1 INTO top.x.u;" == none
#guard classify "UPDATE tab SET val=2 RETURNING val INTO top.r.u;" ==
  some ("postgresql.42P01",[⟨.enclosing,some "u"⟩])
#guard classify "UPDATE tab SET a=2 RETURNING a INTO top.r.u;" == none
#guard classify "UPDATE tab SET a=2 RETURNING x INTO top.r.u;" == none
#guard classify "EXECUTE 'SELECT missing' INTO top.r.v;" == none

open SQLean.PLpgSQL
private def fields : List PLLoopTarget := [⟨some "top","r",some "u"⟩,⟨none,"r",some "v"⟩]
#guard (match observePortal (.live .before) (.fetchQualified .next fields) true (fun _ => 0) 1 with
  | .complete r => r.assignment == .qualifiedRow fields && r.found == some true
  | _ => false)
#guard (match observePortal (.live .before) (.fetchQualified .next fields) true (fun _ => 0) 0 with
  | .complete r => r.assignment == .qualifiedNulls fields && r.found == some false
  | _ => false)

end SQLean.Tests.PLScopedDestinations
