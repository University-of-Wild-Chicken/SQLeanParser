import SQLean.PLpgSQL.InlineAnalysis

namespace SQLean.Tests.InlineAnalysis
open Advanced PLpgSQL.InlineAnalysis

private def rule? (sql : String) : Option String := do
  let .doBlock p ← (Advanced.parse sql).toOption | none
  let stored ← inlinePLSource? sql
  let cert ← check? sql stored p
  return cert.ruleName

-- PG_ROUTINE_OID is available without a named function. Compilation
-- checks the area and the writable variable, not the ASSERT result.
#guard rule? "DO $$DECLARE o oid; BEGIN GET DIAGNOSTICS o = PG_ROUTINE_OID; ASSERT o::text='0'; END$$" ==
  some "stock-local-types"
#guard rule? "DO $$DECLARE v pg_catalog.oid; BEGIN GET CURRENT DIAGNOSTICS v := PG_ROUTINE_OID; END$$" ==
  some "stock-local-types"
#guard rule? "DO $$DECLARE v oid; BEGIN GET STACKED DIAGNOSTICS v = PG_ROUTINE_OID; END$$" == none
#guard rule? "DO $$DECLARE v oid; BEGIN GET DIAGNOSTICS missing = PG_ROUTINE_OID; END$$" == none

-- Rebinding changes the portal consulted at execution. A failed FETCH
-- at execution does not invalidate its compilation.
#guard rule? "DO $$DECLARE c refcursor; v int; BEGIN OPEN c FOR SELECT 1; c := 'missing'; FETCH c INTO v; END$$" ==
  some "stock-local-types"
#guard rule? "DO $$DECLARE c refcursor; v text; BEGIN OPEN c FOR SELECT 's'; FETCH NEXT FROM c INTO v; CLOSE c; END$$" ==
  some "stock-local-types"
#guard rule? "DO $$DECLARE c int; BEGIN OPEN c FOR SELECT 1; END$$" == none
#guard rule? "DO $$DECLARE c refcursor; BEGIN OPEN c FOR SELECT 1; FETCH c INTO z; END$$" == none

-- A two-part variable resolves in its declaration frame, never by
-- treating the label as a composite local or treating FOUND as its field.
#guard rule? "DO $$<<blk>> DECLARE y integer; BEGIN blk.y := 1; END$$" ==
  some "block-qualified-assignment"
#guard rule? "DO $$<<b>> DECLARE x int := 0; y text; BEGIN b.x := x + 1; b.y = 'abc'; END b$$" ==
  some "block-qualified-assignment"
#guard rule? "DO $$<<b>> DECLARE x int; BEGIN other_b.x := 1; END b$$" == none
#guard rule? "DO $$<<b>> DECLARE x int; BEGIN b.missing := 1; END b$$" == none
#guard rule? "DO $$<<b>> DECLARE x int; BEGIN b.found := true; END b$$" == none
#guard rule? "DO $$<<b>> DECLARE x CONSTANT int := 2; BEGIN b.x := 1; END b$$" == none
#guard rule? "DO $$<<b>> DECLARE x int; x int; BEGIN b.x := 1; END b$$" == none

end SQLean.Tests.InlineAnalysis
