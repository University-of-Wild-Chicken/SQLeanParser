import SQLean.RoutineContract.SQLCallee

namespace SQLean.Tests.SQLNamedProjection
open Advanced RoutineContract.SQLCallee
open Lean (Json toJson)

private def inspect (body : String) (definitions : List String)
    (path : List String := ["alt","public"]) : Option (String × Option String × List Nat) := do
  let source := "CREATE FUNCTION wrap(x integer,y text) RETURNS integer LANGUAGE SQL " ++ body
  let .ok (.routine r) := Advanced.parse source | none
  if let some fail := refuse? r then return ((fail.issue.diagnostic.code.drop "postgresql.".length).toString,none,[])
  let ref ← request? r
  let reg := Json.mkObj [("searchPath",toJson path),("definitions",toJson definitions)]
  let doc := Json.mkObj [("tables",Json.arr #[]),("routineRegistry",reg)]
  let cert ← specialize? ref doc.compress
  let placed := cert.selected.bind fun d => CallContract.namedPositions? d ref.plan.command
  return (cert.issue.getD "00000",cert.selected.bind (·.schema),placed.getD [])

private def rev := "CREATE FUNCTION alt.f(b text,a int) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def norm := "CREATE FUNCTION public.f(a int,b text) RETURNS boolean LANGUAGE SQL AS 'SELECT true'"
private def extra := "CREATE FUNCTION alt.f(a int,b int=1,c text=NULL) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def basic := "CREATE FUNCTION alt.f(a integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def wider := "CREATE FUNCTION alt.f(a bigint) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def plain := "CREATE FUNCTION public.f(a integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def other := "CREATE FUNCTION alt.f(z integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
private def proc := "CREATE PROCEDURE alt.f(a integer) LANGUAGE SQL AS 'SELECT 1'"
private def pair := [norm,rev]

#guard inspect "AS 'SELECT f(a=>$1,b=>y)'" pair == some ("00000",some "alt",[1,0])
#guard inspect "AS 'SELECT f(a=>$1,b=>y)'" pair.reverse == some ("00000",some "alt",[1,0])
#guard inspect "AS 'SELECT f(a=>$1,b=>y)'" pair ["public","alt"] == some ("42P13",some "public",[0,1])
#guard inspect "RETURN f(b:=y,a:=x)" pair == some ("00000",some "alt",[0,1])
#guard inspect "RETURN f($1,b:=y)" pair == some ("42P13",some "public",[0,1])
#guard inspect "RETURN public.f(b:=y,a:=x)" pair == some ("42P13",some "public",[1,0])
#guard inspect "BEGIN ATOMIC SELECT alt.f(a=>x,b=>y); END" pair == some ("00000",some "alt",[1,0])
#guard inspect "BEGIN ATOMIC RETURN f(x,c=>y); END" [extra] == some ("00000",some "alt",[0,2])
#guard inspect "RETURN f(a=>x)" [basic,extra] == some ("42725",none,[])
#guard inspect "RETURN f(a=>x)" [other,plain] == some ("00000",some "public",[0])
#guard inspect "RETURN f(a=>x)" [wider,plain] == some ("00000",some "public",[0])
#guard inspect "RETURN f(a=>x)" [extra,plain] == some ("00000",some "alt",[0])
#guard inspect "RETURN f(a=>x)" [proc,plain] == some ("42809",some "alt",[0])
#guard inspect "RETURN f(a=>x)" [] == some ("42883",none,[])
#guard inspect "RETURN f(a=>x,a=>x)" [] == some ("42601",none,[])
#guard inspect "RETURN f(a=>x,y)" pair == some ("42601",none,[])
#guard inspect "RETURN f(x,a=>$1)" pair == some ("42883",none,[])
#guard inspect "RETURN f(a=>'bad')" [basic] == some ("22P02",none,[])
#guard inspect "RETURN f(a=>'bad')" [proc] == some ("42809",some "alt",[0])
#guard inspect "RETURN f(a=>x,a=>y,b=>$3)" [] == some ("42P02",none,[])
#guard inspect "RETURN f(a=>x,b=>other,c=>$3)" [] == some ("42703",none,[])
#guard inspect "RETURN f(a=>x,b=>DEFAULT)" [] == some ("42601",none,[])
#guard inspect "RETURN abs(a=>x,$2)" [] == some ("42601",none,[])
#guard inspect "RETURN f(a=>unknown_fn(),b=>$3)" [] == none
#guard inspect "RETURN f(a=>unknown_column)" [basic] == some ("42703",none,[])
#guard inspect "RETURN f(a=>$3)" [basic] == some ("42P02",none,[])
#guard inspect "RETURN f(a=>x)" [basic] ["public"] == none
#guard inspect "RETURN f(a=>x)" [basic] ["pg_catalog","alt"] == none
#guard inspect "RETURN f(a=>x)" [basic,basic] == none
#guard inspect "RETURN f(a=>x)" ["CREATE FUNCTION alt.f(VARIADIC a integer[]) RETURNS int LANGUAGE SQL AS 'SELECT 1'"] == none
#guard inspect "RETURN abs(a=>x)" [] == none
#guard inspect "BEGIN ATOMIC SELECT f(x); END" [basic,extra] == some ("42725",none,[])
#guard inspect "RETURN f(1,2)" [basic,extra] == some ("00000",some "alt",[0,1])
#guard inspect "RETURN f(NULL)" [wider,plain] == some ("42725",none,[])
#guard inspect "RETURN alt.f($1)" [wider,plain] == some ("00000",some "alt",[0])
#guard inspect "AS 'SELECT other.local_add($1)'" [plain] == none
#guard inspect "AS 'SELECT other.local_add($1)'" [plain] ["other","public"] == some ("42883",none,[])
#guard inspect "AS 'SELECT other.local_add($1)'"
  ["CREATE FUNCTION other.local_add(integer) RETURNS integer LANGUAGE SQL AS 'SELECT $1'"]
  ["other","public"] == some ("00000",some "other",[0])

example (a b : Refusal r) : a.issue = b.issue := a.unique b
example (a : Placement p r slots) : (slots ++ omittedSlots r slots).Nodup := a.once
example (a : Placement p r indexes) (b : Placement p r otherIndexes) : indexes = otherIndexes := a.unique b
example (a : Placement p r slots) (bound : i < r.arguments.length) (gap : i ∉ slots) :
    ∃ e, r.defaults.lookup i = some e := a.omitted bound gap

end SQLean.Tests.SQLNamedProjection
