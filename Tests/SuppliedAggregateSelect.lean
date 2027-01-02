import SQLean.SuppliedAggregateSelect

namespace SQLean.Tests.SuppliedAggregate
open SelectContract

private def table := r#"{"name":"t","columns":[{"name":"a","type":"integer"},{"name":"b","type":"bigint"},{"name":"c","type":"bigint"}]}"#
private def schema (ddl : String) (defs : List String) :=
  "{\"tables\":[" ++ table ++ r#"],"routineRegistry":{"searchPath":["public"],"definitions":"# ++
    (Lean.toJson defs).compress ++ "},\"aggregateDefinition\":" ++ (Lean.toJson ddl).compress ++ "}"

private def one (ddl sql : String) (defs : List String := []) : Option (String × ScalarType) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← SuppliedAggregateSelect.check? (schema ddl defs) q
  guard (c.output.type.nullable && c.output.collation.isNone)
  return (c.output.name,c.output.type.base)

private def avg := "create aggregate agg (sfunc=int4_avg_accum, basetype=int4, stype=_int8, finalfunc=int8_avg, initcond1='{0,0}')"
private def total := "create aggregate agg (sfunc1=int4pl, basetype=int4, stype1=int4, initcond1='0')"
private def countVal := "create aggregate agg (\"any\") (sfunc=int8inc_any, stype=int8, initcond='0')"
private def stars := "create aggregate agg (*) (sfunc=int8inc, stype=int8, initcond='0', parallel=safe)"
private def legacy := "create aggregate agg (sfunc=int8inc, basetype='ANY', stype=int8, initcond='0')"
private def pair := "create aggregate agg (int8,int8) (sfunc=step, stype=int8, initcond='0')"
private def helper := "create function public.step(int8,int8,int8) returns int8 as 'select $1 + $2 + $3' language sql strict immutable"

#guard one avg "select agg(a) as result from t" == some ("result",.numeric [])
#guard one total "select agg(a) from t" == some ("agg",.int32)
#guard one countVal "select agg(a) from t" == some ("agg",.int64)
#guard one stars "select agg(*) from t" == some ("agg",.int64)
#guard one legacy "select agg(*) from t" == some ("agg",.int64)
#guard one pair "select agg(b,c) from t" [helper] == some ("agg",.int64)

-- An empty argument vector has to use the star syntax. The pseudo-type
-- "any" consumes a real input, unlike the old spelling BASETYPE='ANY'.
#guard (one stars "select agg() from t").isNone
#guard (one stars "select agg(a) from t").isNone
#guard (one legacy "select agg(a) from t").isNone
#guard (one countVal "select agg(*) from t").isNone
#guard (one countVal "select agg(b) from t").isNone

-- No implicit widening, name substitution, or loss of query clauses.
#guard (one avg "select agg(missing) from t").isNone
#guard (one total "select agg(b) from t").isNone
#guard (one avg "select agg(a) from missing").isNone
#guard (one avg "select agg(a) from t where a>0").isNone
#guard (one avg "select agg(distinct a) from t").isNone
#guard (one (total.replace "agg (" "_t (") "select _t(a) from t").isNone
#guard (one (total.replace "agg (" "t (") "select t(a) from t").isNone
#guard (one (total.replace "agg (" "abs (") "select abs(a) from t").isNone

-- Check the transition, final function, initial value and SQL body.
#guard (one (avg.replace "int8_avg" "missing") "select agg(a) from t").isNone
#guard (one (avg.replace "{0,0}" "{0}") "select agg(a) from t").isNone
#guard (one pair "select agg(b,c) from t").isNone
#guard (one pair "select agg(a,a) from t" [helper]).isNone
#guard (one pair "select agg(b,c) from t" [helper.replace "$3" "$2"]).isNone
#guard (one pair "select agg(b,c) from t" [helper.replace "strict " ""]).isNone
#guard (one total "select agg(a) from t" [helper]).isNone

end SQLean.Tests.SuppliedAggregate
