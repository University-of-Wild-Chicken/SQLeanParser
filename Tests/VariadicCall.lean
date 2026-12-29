import SQLean.RoutineContract.NamedArguments

namespace SQLean.Tests.VariadicCall
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments

private def simple := "CREATE FUNCTION f(a anyelement, VARIADIC b anyarray) RETURNS anyelement LANGUAGE sql STRICT AS 'SELECT $1'"
private def common := "CREATE FUNCTION f(a anycompatible, VARIADIC b anycompatiblearray) RETURNS anycompatible LANGUAGE sql STRICT AS 'SELECT $1'"
private def onlyTail := "CREATE FUNCTION f(VARIADIC v anyarray) RETURNS anyarray LANGUAGE sql AS 'SELECT $1'"

private def check (decl args : String) : Option (String × List String × List Bool) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let c ← read? r ("SELECT public.f(" ++ args ++ ")")
  let d ← NamedArguments.decide? c
  if let some diag := d.issue then return (diag.code,[],[])
  let (ts,bs) ← d.inputs
  return (d.stage,ts.map UnknownArguments.label,bs)

#guard check simple "1, NULL" == some ("bound",["integer","integer[]"],[false,false])
#guard check simple "1, NULL::int, NULL" == some ("bound",["integer","integer[]"],[false,false])
#guard check simple "NULL::int, 1" == some ("bound",["integer","integer[]"],[true,false])
#guard check simple "1, VARIADIC NULL" == some ("bound",["integer","integer[]"],[false,true])
#guard check simple "NULL, VARIADIC ARRAY[1]" == some ("bound",["integer","integer[]"],[true,false])
#guard check simple "1, VARIADIC ARRAY[]::int[]" == some ("bound",["integer","integer[]"],[false,false])
#guard check simple "a=>1, VARIADIC b=>ARRAY[NULL::int]" == some ("bound",["integer","integer[]"],[false,false])
#guard check simple "1,VARIADIC b:=NULL::integer[]" == some ("bound",["integer","integer[]"],[false,true])
#guard check simple "b=>ARRAY[1], VARIADIC a=>1" == some ("postgresql.42883",[],[])
#guard check simple "a=>1, VARIADIC a=>1" == some ("postgresql.42601",[],[])
#guard check simple "a=>1, VARIADIC ARRAY[1]" == some ("postgresql.42601",[],[])
#guard check simple "1" == some ("postgresql.42883",[],[])
#guard check simple "1, VARIADIC 2" == some ("postgresql.42883",[],[])
#guard check simple "1, ARRAY[1]" == some ("postgresql.42883",[],[])
#guard check simple "1,2::bigint" == some ("postgresql.42883",[],[])
#guard check common "1,2::bigint" == some ("bound",["bigint","bigint[]"],[false,false])
#guard check common "NULL, VARIADIC NULL" == some ("bound",["text","text[]"],[true,true])
#guard check onlyTail "ARRAY[1]" == some ("postgresql.42704",[],[])
#guard check onlyTail "NULL" == some ("postgresql.42804",[],[])
#guard check onlyTail "NULL::integer" == some ("bound",["integer[]"],[false])
#guard check onlyTail "VARIADIC NULL::integer[]" == some ("bound",["integer[]"],[true])
#guard check onlyTail "VARIADIC '{1}'" == none
#guard check simple "1, 'invalid'" == none

example (p q : Expansion call) : p.packed.types = q.packed.types := p.unique q
example (p : Expansion call) : (expandedNulls call).getLast? = some false := p.shape.2
example {r : Advanced.Routine} {s : String} {call : Call r s} (p : Layout call) (h : call.cmd.variadic = true) :
    p.supplied.getLast? = some (PositionalArguments.fixed r) := p.marked h

end SQLean.Tests.VariadicCall
