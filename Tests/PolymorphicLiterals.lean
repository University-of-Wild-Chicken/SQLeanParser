import SQLean.RoutineContract.NamedArguments

namespace SQLean.Tests.PolymorphicLiterals
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments

private def infer (arg : String) : Option (String × Bool) := do
  let src := "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let c ← read? r ("SELECT public.f(a=>" ++ arg ++ ")")
  let [v] := c.values | none
  return (UnknownArguments.label (← v.type),v.isNull)

#guard infer "(-32768)::smallint" == some ("smallint",false)
#guard infer "-32768::smallint" == none
#guard infer "-32767::smallint" == some ("smallint",false)
#guard infer "-2147483648" == some ("integer",false)
#guard infer "2147483648" == some ("bigint",false)
#guard infer "-9223372036854775808" == some ("bigint",false)
#guard infer "9223372036854775808" == none
#guard infer "7::bigint" == some ("bigint",false)
#guard infer "'string'::text" == some ("text",false)
#guard infer "ARRAY[NULL, NULL]" == some ("text[]",false)
#guard infer "ARRAY[]::int[]" == some ("integer[]",false)
#guard infer "ARRAY[1, 2::bigint, NULL]" == some ("bigint[]",false)
#guard infer "ARRAY['a','z'::varchar]" == some ("varchar[]",false)
#guard infer "ARRAY[NULL::integer]" == some ("integer[]",false)
#guard infer "NULL::integer[]" == some ("integer[]",true)
#guard infer "ARRAY[true, 1]" == none
#guard infer "ARRAY[1, 'bad']" == none
#guard infer "ARRAY[32768]::smallint[]" == none
#guard infer "ARRAY[1, NULL]::smallint[]" == some ("smallint[]",false)
#guard infer "ARRAY['bad']::date[]" == none
#guard infer "ARRAY[1]::local_type[]" == none
#guard infer "ARRAY[]" == none
#guard infer "ARRAY[ARRAY[1]]" == some ("integer[]",false)
#guard infer "ARRAY[ARRAY[1], ARRAY[2,3]]" == none
#guard infer "ARRAY[ARRAY[]::integer[], ARRAY[]::integer[]]" == none
#guard infer "ARRAY[ARRAY[1], ARRAY[2::bigint]]" == none
#guard infer "'opaque'" == none

private def resolve (args : String) : Option (List String × List Bool) := do
  let src := "CREATE FUNCTION f(a anyelement, b anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let c ← read? r ("SELECT public.f(" ++ args ++ ")")
  let d ← NamedArguments.decide? c
  let (types,flags) ← d.inputs
  return (types.map UnknownArguments.label,flags)

#guard resolve "b=>'b',a=>'a'::text" == some (["text","text"],[false,false])
#guard resolve "a=>'a',b=>NULL::varchar" == some (["varchar","varchar"],[false,true])
#guard resolve "a=>'x',b=>1" == none
#guard resolve "a=>'x',b=>ARRAY['x']" == none
#guard resolve "a=>'x',b=>'y'" == none

example (p : Literal.ArrayTyping cells target t) (q : Literal.ArrayTyping cells target u) : t = u := p.unique q

example (p : Literal.ArrayTyping cells target t) :
    ∀ e ∈ cells, Literal.converts t e = true := by
  exact p.convertsAll

end SQLean.Tests.PolymorphicLiterals
