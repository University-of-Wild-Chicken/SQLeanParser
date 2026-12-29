import SQLean.RoutineContract.TargetCall

namespace SQLean.Tests.TargetCall
open SQLean SQLean.RoutineContract SQLean.RoutineContract.NamedArguments
open SQLean.RoutineContract.TargetCall

private def inspect (decl query : String) : Option (String × String × Nat) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let c ← read? r query
  let d ← NamedArguments.decide? c
  if let some e := d.issue then return ("",e.code,0)
  let p ← TargetCall.certify? d
  let ty := if p.columns.length > 1 then "record" else UnknownArguments.label p.column.type.base
  return (p.column.name,ty,p.columns.length)

private def scalar := "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
private def named := "CREATE FUNCTION f(x anyelement, OUT y anyelement) LANGUAGE sql AS 'SELECT $1'"
private def pair := "CREATE FUNCTION f(x anyelement, OUT i anyelement, OUT j anyarray) LANGUAGE sql AS 'SELECT $1,ARRAY[$1]'"
private def table := "CREATE FUNCTION f(x anyrange) RETURNS TABLE(l anyelement,u anyelement) LANGUAGE sql AS 'SELECT lower(x),upper(x)'"
private def defaulted := "CREATE FUNCTION f(a anyelement, OUT z anyelement, b anyelement = NULL) LANGUAGE sql AS 'SELECT $1'"
private def conflict := "CREATE FUNCTION f(a anyelement, b anyelement = 'q'::text) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"

#guard inspect scalar "SELECT public.f(1)" == some ("f","integer",1)
#guard inspect named "SELECT public.f(1)" == some ("f","integer",1)
#guard inspect named "SELECT public.f(1) AS x" == some ("x","integer",1)
#guard inspect pair "SELECT public.f(1) AS rec" == some ("rec","record",2)
#guard inspect table "SELECT public.f(numrange(3.125::numeric,7.625::numeric))" == some ("f","record",2)
#guard inspect scalar "SELECT public.f(ARRAY[-2.5,3e1])" == some ("f","numeric[]",1)
#guard inspect scalar "SELECT public.f(nummultirange(numrange(-2.3,1e-7)))" == some ("f","nummultirange",1)
#guard inspect scalar "SELECT public.f(numrange(1.0001,1.00001))" == none
#guard inspect scalar "SELECT public.f(numrange(1.001,1001e-3))" == some ("f","numrange",1)
#guard inspect scalar "SELECT public.f(numrange(2.1,2.09))" == none
#guard inspect scalar "SELECT public.f(1e10000000)" == none
#guard inspect defaulted "SELECT public.f(1)" == some ("f","integer",1)
#guard inspect defaulted "SELECT public.f(1,2)" == some ("f","integer",1)
#guard inspect defaulted "SELECT public.f(1,2,3)" == some ("","postgresql.42883",0)
#guard inspect conflict "SELECT public.f(1)" == some ("","postgresql.42804",0)
#guard inspect conflict "SELECT public.f(1,NULL::text)" == some ("","postgresql.42883",0)
#guard inspect conflict "SELECT public.f(NULL)" == some ("f","text",1)
#guard inspect scalar "SELECT public.f(NULL)" == some ("","postgresql.42804",0)
#guard inspect scalar "SELECT public.f(1) FROM t" == none
#guard inspect scalar "SELECT public.f(1) ORDER BY 1" == none
#guard inspect scalar "SELECT public.f(1), 1" == none
#guard inspect scalar "SELECT f(1)" == none
#guard inspect scalar "SELECT other.f(1)" == none

example (p : TargetCall.Projection d) : d.issue = none := p.boundSuccessfully
example (p : TargetCall.Projection d) (many : 1 < p.columns.length) :
    p.column.type.base = .catalogAtom .anonymousRecord := (p.row many).2
example (p : Layout call) (h : call.cmd.namedArguments = []) :
    p.supplied = List.range call.cmd.arguments.length := positional p h

end SQLean.Tests.TargetCall
