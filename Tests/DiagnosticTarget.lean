import SQLean.PLpgSQL.DiagnosticTarget

namespace Tests.DiagnosticTarget
open SQLean SQLean.PLpgSQL

private def definition (target : String) (arg := "counter") (item := "ROW_COUNT")
    (result := "void") (before := "") (fn := "read_count") : String :=
  s!"CREATE FUNCTION {fn}({arg} {target}) RETURNS {result} AS $$BEGIN {before}GET DIAGNOSTICS {arg} = {item}; RETURN; END;$$ LANGUAGE plpgsql;"

-- The initial refusal, both compiler timings and the domain control
-- are checked for a single input whose name can vary independently.
private def diagnostic? (src : String) : Option (String × String × String × String × Bool) := do
  let ⟨_,c⟩ ← PLpgSQL.DiagnosticTarget.certify? src
  return (c.name,c.initial.code,c.early.issue.code,c.late.issue.code,!c.shadowed && c.scalar.control.locals.writable c.operand.first)

private def both (src name : String) : Bool := Id.run do
  let .ok stmt := Advanced.parse src | return false
  let expected := some (name,"postgresql.42704","postgresql.42601","postgresql.42601",true)
  return diagnostic? src == expected && diagnostic? (Advanced.renderPostgres stmt) == expected

#guard both (definition "metric") "counter"
#guard both (definition "WSlot" "x" (fn := "fx")) "x"
#guard diagnostic? (definition "metric" "found") == none
-- CURRENT is optional and erased by rendering. DIAGNOSTICS is
-- mandatory, so a parameter with that name interferes in both forms.
private def keywordPair (src : String) : Option (Bool × Bool) := do
  let .ok stmt := Advanced.parse src | none
  let ⟨_,a⟩ ← PLpgSQL.DiagnosticTarget.certify? src
  let ⟨_,b⟩ ← PLpgSQL.DiagnosticTarget.certify? (Advanced.renderPostgres stmt)
  return (a.shadowed,b.shadowed)

#guard keywordPair (definition "metric" "diagnostics") == some (true,true)
#guard keywordPair ((definition "metric" "diagnostics").replace "GET " "GET CURRENT ") == some (true,true)
#guard keywordPair ((definition "metric" "current").replace "GET " "GET CURRENT ") == some (true,false)
#guard keywordPair ((definition "metric" "current").replace "GET " "GET /* area */ CURRENT ") == some (true,false)
#guard keywordPair ((definition "metric" "current").replace "GET " "GET /* GET CURRENT */ ") == some (false,false)
#guard keywordPair ((definition "metric" "x").replace "GET " "GET CURRENT ") == some (false,false)
#guard both (definition "metric" "current") "current"
#guard both (definition "metric" "row_count") "row_count"
#guard diagnostic? (definition "metric" (item := "PG_CONTEXT")) == none
#guard diagnostic? (definition "metric" (result := "metric")) == none
#guard diagnostic? (definition "metric" (before := "NULL; ")) == none
#guard diagnostic? ((definition "metric").replace "counter =" "unknown_var =") == none
#guard diagnostic? ((definition "metric").replace "GET DIAGNOSTICS" "GET STACKED DIAGNOSTICS") == none
#guard ["int", "regclass", "pg_metric", "_metric", "read_count",
  String.ofList (List.replicate 63 'x')].all (fun t => (diagnostic? (definition t)).isNone)

end Tests.DiagnosticTarget
