import SQLean.PLpgSQL.DomainCalls

namespace SQLean.Tests.DomainChecks
open PLpgSQL PLpgSQL.ValueEntry PLpgSQL.DomainChecks

private def accepts (f : Form) (checks : List String) (v : f.Value) (nn := false) : Option Bool := do
  let tests ← compile? f checks
  return (check nn tests v).isNone

-- A SQL NULL propagates through comparison. A domain CHECK rejects only FALSE.
#guard accepts .integer ["VALUE BETWEEN -1 AND 2", "NOT (VALUE = 0)"] none == some true
#guard accepts .integer ["VALUE BETWEEN -1 AND 2", "NOT (VALUE = 0)"] (some 0) == some false
#guard accepts .integer ["(VALUE >= '-1'::integer)", "(VALUE <> 0)"] (some (-1)) == some true
#guard accepts .integer ["VALUE IS NOT DISTINCT FROM 2"] none == some false
#guard accepts .integer ["VALUE IS NULL"] none true == some false
#guard accepts .integer ["VALUE NOT IN (0,1,2)"] (some 2) == some false
#guard accepts .integer ["VALUE <> ALL (ARRAY[0,1,2])"] (some 2) == some false
#guard accepts .integer ["VALUE = ANY (ARRAY[1,NULL::integer])"] (some 2) == some true
#guard accepts .integer ["VALUE = ANY (ARRAY[1,2])"] (some 3) == some false
#guard accepts .integer ["VALUE IN (1,bad(VALUE))"] (some 1) == none
#guard accepts .text ["length(VALUE) = 2 AND octet_length(VALUE) = 5"] (some "à雪") == some true
#guard accepts .text ["VALUE <> 'a''b'::text"] (some "a'b") == some false

-- The empty array has cardinality zero and no first dimension.
#guard accepts .pair ["cardinality(VALUE) = 0 AND array_length(VALUE, 1) IS NULL"] (some []) == some true
#guard accepts .pair ["(VALUE)[0] IS NULL AND VALUE[2] IS NULL"] (some [some 7]) == some true
#guard accepts .pair ["VALUE[1] IS DISTINCT FROM VALUE[2]"] (some [none,none]) == some false
#guard accepts .overwrite ["VALUE[1] < VALUE[2]"] (some [none,none]) == some true
#guard accepts .integer ["VALUE IS NULL OR bad(VALUE)"] none == none
#guard accepts .integer ["array_length(VALUE,1) = 2"] none == none
#guard accepts .integer ["$1 > 0"] (some 1) == none
#guard accepts .pair ["VALUE[2147483648] IS NULL"] none == none

private def helper (expression : String) (name : Option Name) := do
  let e ← (Advanced.parseExpression expression).toOption
  let test ← project? .integer (.argument name) e
  return test.eval (some 5)

#guard helper "x > 2 AND $1 <= 6" (some "x") == some (some true)
#guard helper "$1 = 5" none == some (some true)
#guard helper "x > 2 AND VALUE <= 6" (some "x") == none
#guard helper "x > 2 AND $2 <= 6" (some "x") == none

example (x : Option Int) :
    firstRefusal true [.compare .gt .value (.literal 0)] 0 [none,x] = some (0,"23502") := rfl

example (nn : Bool) (t : Test f) (xs : List (Test f)) (x : f.Value)
    (unknown : t.eval x = none) : check nn (t :: xs) x = check nn xs x := by
  simp [PLpgSQL.DomainChecks.check,unknown]

example (a b : Nat) : DomainCalls.positiveRun true [] none (some (-2147483648)) (some (a,b)) =
    .error "23502" := rfl

example : DomainCalls.positiveRun false [] (some 1) (some (-2147483647)) (some (1,1)) =
    .error "22003" := rfl

end SQLean.Tests.DomainChecks
