import SQLean.RoutineContract.ProcedureSlots

namespace SQLean.Tests.ProcedureSlots
open RoutineContract RoutineContract.NamedArguments

private def inspect (decl sql : String) :
    Option (String × List String × List Bool × List Nat × List Nat) := do
  let .ok (.routine r) := Advanced.parse decl | none
  let call ← NamedArguments.read? r sql
  let d ← NamedArguments.decide? call
  if let some issue := d.issue then return (issue.code,[],[],[],[])
  let c ← RoutineContract.ProcedureSlots.certify? d
  let slots := c.descriptor.slots
  return (d.stage,c.types.map UnknownArguments.label,c.flags,
    (RoutineContract.ProcedureSlots.body slots).map (·.position),
    (RoutineContract.ProcedureSlots.result slots).map (·.position))

private def before := "CREATE PROCEDURE p(OUT a anyelement, b integer, INOUT c anyelement) LANGUAGE SQL AS 'SELECT $2,$2'"
private def invoke (decl args : String) := inspect decl ("CALL public.p(" ++ args ++ ")")

#guard invoke before "NULL::bigint, 2, NULL" ==
  some ("bound",["integer","bigint"],[false,true],[1,2],[0,2])
#guard invoke before "1, NULL, 2" == some ("bound",["integer","integer"],[true,false],[1,2],[0,2])
#guard invoke before "'placeholder', 1, 'value'::text" ==
  some ("bound",["integer","text"],[false,false],[1,2],[0,2])
#guard invoke before "'noninteger', 1, 2" == none
#guard invoke before "NULL, 2, NULL" == some ("postgresql.42804",[],[],[],[])
#guard invoke before "NULL::text, 2, 3" == some ("postgresql.42883",[],[],[],[])
#guard invoke before "1, 2" == some ("postgresql.42883",[],[],[],[])
#guard inspect before "CALL p(NULL, 1, 2)" == none
#guard inspect before "CALL public.q(NULL, 1, 2)" == none
#guard inspect before "SELECT public.p(NULL, 1, 2)" == none

private def outArray := "CREATE PROCEDURE p(a anyelement, OUT b anyelement, OUT c anyarray) LANGUAGE SQL AS 'SELECT $1,ARRAY[$1]'"
#guard invoke outArray "NULL, NULL, ARRAY[1]" == some ("bound",["integer"],[true],[0],[1,2])
#guard invoke outArray "ARRAY[1], NULL, NULL" == some ("postgresql.42704",[],[],[],[])

private def saved := "CREATE PROCEDURE p(a anyelement, OUT b anyelement, c anyelement DEFAULT 'd'::text) LANGUAGE SQL AS 'SELECT $1'"
#guard invoke saved "NULL, NULL" == some ("bound",["text","text"],[true,false],[0,2],[1])
#guard invoke saved "1, NULL" == some ("postgresql.42804",[],[],[],[])
#guard invoke saved "1, NULL, NULL" == some ("bound",["integer","integer"],[false,true],[0,2],[1])

private def packed := "CREATE PROCEDURE p(INOUT a anyelement, VARIADIC b anyarray) LANGUAGE SQL AS 'SELECT $1'"
#guard invoke packed "1, NULL, NULL" == some ("bound",["integer","integer[]"],[false,false],[0,1],[0])
#guard invoke packed "NULL, VARIADIC NULL::integer[]" == some ("bound",["integer","integer[]"],[true,true],[0,1],[0])
#guard invoke packed "NULL, VARIADIC ARRAY[1,2]" == some ("bound",["integer","integer[]"],[true,false],[0,1],[0])
#guard invoke packed "1" == some ("postgresql.42883",[],[],[],[])
#guard invoke packed "1, 2::bigint" == some ("postgresql.42883",[],[],[],[])
#guard inspect packed "SELECT public.p(1,2)" == none

end SQLean.Tests.ProcedureSlots
