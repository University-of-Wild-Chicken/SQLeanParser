import SQLean.PLpgSQL.DomainCalls

namespace SQLean.Tests.PLpgSQLDomainArrays
open PLpgSQL PLpgSQL.ValueEntry PLpgSQL.DomainChecks

private def test (expr : String) (xs : DomainArrays.Datum) : Option (Option Bool) := do
  let [t] ← compile? .pair [expr] | none
  return t.eval xs

private def row := some [some (1 : Int), none]
private def yes := some (some true)
private def no := some (some false)

-- A null element compares equal to itself in array equality. It cannot
-- witness either overlap or containment and does match a null needle.
#guard test "VALUE = ARRAY[1,NULL::integer]" row == yes
#guard test "VALUE = ARRAY[VALUE[1],NULL::integer]" row == yes
#guard test "VALUE IS DISTINCT FROM ARRAY[1,NULL::integer]" row == no
#guard test "VALUE IS NOT DISTINCT FROM NULL::integer[]" none == yes
#guard test "VALUE = NULL::integer[]" none == some none
#guard test "VALUE @> VALUE" row == no
#guard test "VALUE @> ARRAY[1,1]" row == yes
#guard test "ARRAY[1,1] <@ VALUE" row == yes
#guard test "VALUE <@ ARRAY[1,NULL::integer]" row == no
#guard test "VALUE && ARRAY[NULL::integer]" row == no
#guard test "VALUE && ARRAY[VALUE[1]]" row == yes
#guard test "VALUE @> ARRAY[]::integer[]" (some []) == yes
#guard test "VALUE && ARRAY[]::integer[]" (some []) == no
#guard test "VALUE && ARRAY[]::integer[]" none == some none
#guard test "array_position(VALUE,NULL) = 2" row == yes
#guard test "pg_catalog.array_position(VALUE,VALUE[2]) = 2" row == yes
#guard test "array_position(VALUE,1) IS NULL" none == yes
#guard test "array_position(VALUE,1) = 1" (some [some 1,some 1]) == yes
#guard test "array_position(VALUE,2) IS NULL" row == yes

#guard test "array_position(VALUE,1,2) = 2" (some [some 1,some 1]) == yes
#guard test "array_position(VALUE,1,-1) = 1" row == yes
#guard test "array_position(VALUE,1,2147483647) IS NULL" row == yes
#guard test "array_positions(VALUE,NULL) = ARRAY[2]" row == yes
#guard test "array_positions(VALUE,2) = ARRAY[]::integer[]" row == yes
#guard test "array_positions(VALUE,1) = ARRAY[1,2]" (some [some 1,some 1]) == yes
#guard test "array_positions(VALUE,1) = ARRAY[]::integer[]" none == some none
#guard test "array_remove(VALUE,NULL) = ARRAY[1]" row == yes
#guard test "array_replace(VALUE,NULL,0) = ARRAY[1,0]" row == yes
#guard test "array_replace(VALUE,1,NULL) = ARRAY[NULL::integer,NULL::integer]" row == yes
#guard test "array_append(VALUE,1) = ARRAY[1]" none == yes
#guard test "array_prepend(2,VALUE) = ARRAY[2,1,NULL]" row == yes
#guard test "array_remove(array_append(VALUE,NULL),NULL) = ARRAY[1]" row == yes
#guard test "array_position(VALUE,1,NULL::integer) IS NULL" row == none
#guard test "array_positions(VALUE,NULL) = ARRAY[NULL::text]" row == none

-- Bound and cell comparisons, including nulls last and the prefix rule.
#guard test "VALUE > ARRAY[1,2147483647]" row == yes
#guard test "VALUE < ARRAY[2]" row == yes
#guard test "VALUE >= ARRAY[1]" row == yes
#guard test "VALUE <= ARRAY[1,NULL]" row == yes
#guard test "VALUE <> ARRAY[1,NULL]" row == no
#guard test "VALUE < ARRAY[1]" (some []) == yes

-- Empty vectors and null vectors are different even with a null needle.
#guard test "NULL::integer = ANY(VALUE)" (some []) == no
#guard test "NULL::integer = ALL(VALUE)" (some []) == yes
#guard test "NULL::integer = ALL(VALUE)" none == some none
#guard test "0 = ANY(VALUE)" row == some none
#guard test "0 = ALL(VALUE)" row == no
#guard test "1 = SOME(VALUE)" row == yes
#guard test "1 = ALL(VALUE)" row == some none
#guard test "VALUE[2] <> ANY(ARRAY[]::integer[])" row == no
#guard test "VALUE[1] <= ALL(VALUE)" row == some none
#guard test "(VALUE[1] <= ALL(VALUE)) IS UNKNOWN" row == yes

-- Project the complete expression before evaluation. Do not guess a
-- type for a bare array of unknowns or accept a nested vector.
#guard test "VALUE && ARRAY[NULL]" row == none
#guard test "VALUE && ARRAY[]" row == none
#guard test "VALUE @> ARRAY[1,2147483648]" row == none
#guard test "VALUE = ARRAY[ARRAY[1]]" row == none
#guard test "VALUE = ANY(ARRAY[ARRAY[1]])" row == none
#guard test "VALUE @> ARRAY[bad(VALUE)]" none == none
#guard test "VALUE = ARRAY[1] OR 1 = ANY(missing)" none == none
#guard test "VALUE[1] = ANY(NULL::text[])" row == none
#guard test "public.array_position(VALUE,1) = 1" row == none
#guard test "array_position(VALUE,VALUE) IS NULL" row == none

end SQLean.Tests.PLpgSQLDomainArrays
