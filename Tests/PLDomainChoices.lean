import SQLean.PLpgSQL.DomainCalls

namespace SQLean.Tests.PLDomainChoices
open PLpgSQL PLpgSQL.ValueEntry PLpgSQL.DomainChecks

private def result (f : Form) (predicate : String) (v : f.Value) : Option (Option Bool) := do
  let [t] ← compile? f [predicate] | none
  return t.eval v

-- All-null inputs produce SQL NULL even for an extremum.
#guard result .integer "LEAST(VALUE,NULL::integer) = 1" none == some none
#guard result .integer "GREATEST(VALUE,1,NULL::integer,2) = 2" none == some (some true)
#guard result .integer "COALESCE(NULLIF(VALUE,1),2,3) = 2" (some 1) == some (some true)
#guard result .integer "NULLIF(VALUE,NULL::integer) IS NULL" (some 1) == some (some false)
#guard result .integer "(VALUE > 0) IS NOT FALSE" none == some (some true)
#guard result .integer "(VALUE < 2) IS UNKNOWN" (some 1) == some (some false)
#guard result .integer "((VALUE > 1) IS FALSE) IS TRUE" (some 0) == some (some true)
#guard result .text "VALUE IS DISTINCT FROM 'à'::text" none == some (some true)
#guard result .text "'à'::text IS NOT DISTINCT FROM VALUE" (some "à") == some (some true)
#guard result .text "VALUE IS DISTINCT FROM NULL::text" none == some (some false)
#guard result .text "LEAST(length(VALUE),octet_length(VALUE)) = 1" (some "雪") == some (some true)

#guard result .integer "FALSE" none == some (some false)

-- A selected null result stops CASE. A null condition skips an arm.
#guard result .integer "CASE WHEN VALUE = 0 THEN FALSE WHEN TRUE THEN TRUE END" none == some (some true)
#guard result .integer "CASE WHEN TRUE THEN NULL::boolean ELSE FALSE END" (some 0) == some none
#guard result .integer "CASE WHEN VALUE = 1 THEN TRUE END" (some 0) == some none
#guard result .integer "COALESCE((VALUE = 1),FALSE,TRUE)" none == some (some false)
#guard result .integer "NULLIF((VALUE = 1), FALSE)" (some 0) == some none
#guard result .integer "(VALUE = 1) IS NULL" none == some (some true)
#guard result .integer "CASE WHEN TRUE THEN FALSE ELSE bad(VALUE) END" none == none
#guard result .integer "CASE WHEN TRUE THEN FALSE ELSE 2 END" none == none

-- Empty and null arrays have no lower bound. A null element still occupies a position.
#guard result .pair "array_ndims(VALUE) = 1" (some []) == some none
#guard result .pair "array_lower(VALUE,1) IS NULL" none == some (some true)
#guard result .pair "array_upper(VALUE,1) = 2" (some [none,none]) == some (some true)
#guard result .pair "array_lower(VALUE,0) IS NULL" (some [none,none]) == some (some true)
#guard result .pair "array_length(VALUE,2) IS NULL" (some [none,none]) == some (some true)
#guard result .overwrite "COALESCE(VALUE[2],VALUE[1]) > 1" (some [some 2,none]) == some (some true)

-- The first operand cannot mask an invalid or unprojected alternative.
#guard result .integer "COALESCE(1,unknown(VALUE)) = 1" none == none
#guard result .integer "LEAST(VALUE,2147483648) IS NULL" none == none
#guard result .integer "GREATEST(VALUE,NULL::text) IS NULL" none == none
#guard result .integer "array_upper(VALUE,2) IS NULL" none == none
#guard result .text "VALUE IS DISTINCT FROM NULL::integer" none == none
#guard result .pair "array_lower(VALUE,VALUE[1]) = 1" none == none

private def helper :=
  "CREATE FUNCTION accept_value(v integer) RETURNS boolean LANGUAGE plpgsql IMMUTABLE AS $$ BEGIN RETURN COALESCE(NULLIF($1,0), v,1) > 0; END; $$;"
#guard result .integer helper none == some (some true)
#guard result .integer helper (some 0) == some (some false)
#guard result .text helper none == none
#guard (compile? .integer [helper,helper]).isNone
#guard result .integer (helper.replace "IMMUTABLE" "IMMUTABLE STRICT") none == some none
#guard result .integer (helper.replace "IMMUTABLE" "IMMUTABLE STRICT") (some 0) == some (some false)
#guard (compile? .integer [helper.replace "IMMUTABLE" "IMMUTABLE STRICT STRICT"]).isNone

example (xs : List (Option Int)) (n : Int) :
    xs.foldl Choice.first.pick (some n) = some n := by rw [Choice.coalesce]; rfl

example (x y z : Option Int) (v : Int)
    (bad : (Choice.greatest.pick x y).any (· > v)) :
    run .overwrite (check false [
      .compare .le (.choose .greatest (.cell .overwrite 1) (.cell .overwrite 2)) (.literal v)])
      (x,y,z) = .error "23514" := by
  change assign _ _ [none, some [x,y]] = _
  apply firstFailure (before := [none]) (after := [])
  · simp [DomainChecks.check,Test.eval,Number.eval,Vector.read,Choice.pick]
  · simp [DomainChecks.check,Test.eval,Number.eval,Vector.read,guard]
    cases h : Choice.greatest.pick x y <;> simp_all [compareInt]

end SQLean.Tests.PLDomainChoices
