import SQLean.RoutineContract.NamedArguments

namespace SQLean.Tests.ValuesArguments
open RoutineContract RoutineContract.NamedArguments

private def assess (params result args rows : String) :
    Option (String × List String × List Bool) := do
  let src := "CREATE FUNCTION f(" ++ params ++ ") RETURNS " ++ result ++ " LANGUAGE SQL AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse src | none
  let caller := "SELECT public.f(" ++ args ++ ") FROM (VALUES " ++ rows ++ ") AS v(x,y)"
  match ← readResult? r caller with
  | .error e => return (e.failure.state,[],[])
  | .ok c =>
    let d ← decide? c
    if let some (ts,fs) := d.inputs then
      return (d.stage,ts.map UnknownArguments.label,fs)
    return ((← d.issue).code,[],[])

private def simple := assess "a anyarray,b anyelement" "anyarray"
private def common := assess "a anycompatiblearray,b anycompatible" "anycompatiblearray"

#guard simple "b=>y,a=>v.x" "(ARRAY[1],2),(ARRAY[3::bigint],4::bigint)" ==
  some ("bound",["bigint[]","bigint"],[false,false])
#guard simple "x,y" "(ARRAY[1],2),(ARRAY[3],4::bigint)" == some ("postgresql.42883",[],[])
#guard common "x,v.y" "(ARRAY[1],2),(ARRAY[3],4::bigint)" ==
  some ("bound",["bigint[]","bigint"],[false,false])
#guard simple "x,y" "(NULL,NULL),(NULL::int[],NULL::int)" ==
  some ("bound",["integer[]","integer"],[true,true])
#guard simple "x,y" "(ARRAY[1],NULL),(ARRAY[2],NULL)" == some ("postgresql.42883",[],[])
#guard assess "variadic a anyarray" "anyelement" "x,v.y" "(1,NULL::int),(2,NULL)" ==
  some ("bound",["integer[]"],[false])
#guard assess "variadic a anyarray" "anyelement" "VARIADIC v.x" "(NULL::int[],1)" ==
  some ("bound",["integer[]"],[true])
#guard simple "x,missing,z.a" "(1,2)" == some ("42703",[],[])
#guard simple "x,z.a,missing" "(1,2)" == some ("42P01",[],[])
#guard (simple "v,y" "(1,2)").isNone
#guard (simple "x,y" "(ARRAY[1],NULL),(ARRAY[3],4::bigint)").isNone
#guard (simple "x,y" "(ARRAY[1],1),(ARRAY[2],'bad')").isNone
#guard simple "x,y" "(ARRAY[1],1),(ARRAY[2],true)" == some ("42804",[],[])
#guard simple "x,missing" "(ARRAY[1],1),(ARRAY[true],2)" == some ("42846",[],[])
#guard (simple "x,missing" "(ARRAY[1],1),(ARRAY[true],absent)").isNone

private def plan (args rows : String) : Option Bool := do
  let src := "CREATE FUNCTION f(anyelement,anyelement) RETURNS anyelement STRICT LANGUAGE SQL AS 'SELECT $1+$2'"
  let .ok (.routine r) := Advanced.parse src | none
  let c ← read? r ("SELECT public.f(" ++ args ++ ") FROM (VALUES " ++ rows ++ ") AS v(x)")
  let d ← decide? c
  let (_,flags) ← d.inputs
  guard (nullInputAction? r flags == some .returnNull)
  strictPlan? c

#guard plan "v.x,x" "(NULL::bool),(NULL)" == some true
#guard plan "x,x" "(NULL::bool)" == some false
#guard plan "x,NULL" "(NULL::bool),(NULL)" == some false
#guard (plan "x,x" "(true),(false)").isNone

end SQLean.Tests.ValuesArguments
