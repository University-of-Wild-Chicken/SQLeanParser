import SQLean.RoutineContract.SQLCallee
import SQLean.RoutineContract.SQLInputs
import SQLean.RoutineContract.SQLInstallation

namespace SQLean.Tests.SQLInstallation
open Advanced RoutineContract

private def kind? (sql : String) : Option String := do
  let .ok (.routine r) := Advanced.parse sql | none
  if let some req := SQLCallee.request? r then return req.plan.site.label
  return (← SQLInputs.request? r).plan.detail.1

private def call (x : String) :=
  kind? ("create function sample(x int) returns int language sql as 'select " ++ x ++ "'")

#guard call "local_add(x+$1)" == some "projection"
#guard call "public.local_add($1)" == some "projection"
#guard (call "local_add($2)").isNone
#guard (call "local_add(y)").isNone
#guard (call "sample($1)").isNone
#guard (call "abs($1)").isNone
-- Identifying a qualified call does not supply its schema or choose an overload.
#guard call "other.local_add($1)" == some "projection"
#guard (call "pg_temp.local_add($1)").isNone
#guard (call "local_add($1) from news").isNone

private def next (x : String) :=
  kind? ("create function sample() returns int language sql return nextval('" ++ x ++ "')")

#guard next "id_source" == some "regclass-input"
#guard (next "999").isNone
#guard (next "a.b").isNone
#guard (next "Quoted").isNone
#guard (next "").isNone

private def defaultRow (value : String) :=
  kind? ("create function sample(x int default (('" ++ value ++ "'::src).a)) returns int language sql as 'select $1'")

#guard defaultRow "(0,1)" == some "composite-default"
#guard (defaultRow "(1,2,3)").isNone
#guard (defaultRow "(bad,1)").isNone
#guard (defaultRow "(1,10000000000)").isNone

private def install? (sql : String) : Option String := do
  let .ok stmt := Advanced.parse sql | none
  let c ← RoutineContract.SQLInstallation.request? sql stmt
  return c.need.detail.1

#guard install? "create function sample(x int) returns int language sql window as 'select $1'" == some "window"
#guard install? "create function sample() returns int language sql as 'select 1','abc'" == some "two-as-strings"
#guard (install? "create function sample() returns int language sql as 'select 1'").isNone
#guard (install? "create procedure sample() language plpgsql as 'begin end'").isNone

end SQLean.Tests.SQLInstallation
