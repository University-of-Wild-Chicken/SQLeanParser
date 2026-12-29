import SQLean.RoutineContract.NamedArguments

namespace SQLean.Tests.PolymorphicNamed
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments

private def check (decl sql : String) : Option (String × List String × List Bool) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let c ← read? r sql
  let d ← NamedArguments.decide? c
  if let some diag := d.issue then return (diag.code,[],[])
  let (ts,bs) ← d.inputs
  return (d.stage,ts.map UnknownArguments.label,bs)

private def fn := "CREATE FUNCTION f(a anyelement, b anyelement = NULL, flag bool = true) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
private def test (args : String) := check fn ("SELECT public.f(" ++ args ++ ")")

#guard test "a=>1, b=>NULL" == some ("bound",["integer","integer","boolean"],[false,true,false])
#guard test "1, flag := FALSE" == some ("bound",["integer","integer","boolean"],[false,true,false])
#guard test "flag := true, b => 1, a => NULL" == some ("bound",["integer","integer","boolean"],[true,false,false])
#guard test "a=>NULL" == some ("postgresql.42804",[],[])
#guard test "a=>1, b=>true" == some ("postgresql.42883",[],[])
#guard test "b=>1" == some ("postgresql.42883",[],[])
#guard test "a=>1, 2" == some ("postgresql.42601",[],[])
#guard test "1,a=>2" == some ("postgresql.42883",[],[])
#guard test "a=>1,a=>2" == some ("postgresql.42601",[],[])
#guard test "a=>'x'" == none
#guard test "a=>NULL::local_type" == none
#guard test "1" == some ("bound",["integer","integer","boolean"],[false,true,false])
#guard test "1, NULL, true" == some ("bound",["integer","integer","boolean"],[false,true,false])
#guard test "1, 2, true, false" == some ("postgresql.42883",[],[])
#guard check fn "SELECT public.f(a=>1) FROM t" == none
#guard check fn "SELECT public.other(a=>1)" == none

private def defText := "CREATE FUNCTION f(a anyelement, b anyelement='q'::text) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
#guard check defText "SELECT public.f(a=>1)" == some ("postgresql.42804",[],[])
#guard check defText "SELECT public.f(a=>1,b=>NULL::text)" == some ("postgresql.42883",[],[])
#guard check defText "SELECT public.f(a=>NULL)" == some ("bound",["text","text"],[true,false])

private def outBefore := "CREATE FUNCTION f(a anyelement, out b anyelement, c anyelement default NULL) LANGUAGE sql AS 'SELECT $1'"
#guard check outBefore "SELECT public.f(a=>1)" == some ("bound",["integer","integer"],[false,true])
#guard check outBefore "SELECT public.f(c=>1,a=>NULL)" == some ("bound",["integer","integer"],[true,false])
#guard check outBefore "SELECT public.f(b=>1,a=>NULL)" == some ("postgresql.42883",[],[])

private def proc := "CREATE PROCEDURE p(a anyelement, OUT b anyelement) LANGUAGE sql AS 'SELECT $1'"
#guard check proc "CALL public.p(b=>NULL,a=>1)" == some ("bound",["integer"],[false])
#guard check proc "CALL public.p(b=>NULL::bigint,a=>NULL)" == some ("bound",["bigint"],[true])

private def common := "CREATE FUNCTION f(x anycompatible,y anycompatible) RETURNS anycompatiblearray LANGUAGE sql AS 'SELECT ARRAY[$1,$2]'"
#guard check common "SELECT public.f(y=>NULL::text,x=>NULL::varchar)" == some ("bound",["text","text"],[true,true])
#guard check common "SELECT public.f(x=>NULL::varchar,y=>NULL::text)" == some ("bound",["varchar","varchar"],[true,true])

example (p q : Layout call) : p.rows = q.rows := p.unique q
example (p : Layout call) : (p.rows.map Prod.fst).Nodup := p.once
example (a b : Binding p) : a.inputs = b.inputs := a.unique b

end SQLean.Tests.PolymorphicNamed
