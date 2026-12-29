import SQLean.RoutineContract.SQLFilteredRows
import SQLean.RoutineContract.SQLParameterResult
import SQLean.RoutineContract.SQLSignature

namespace SQLean.Tests.SQLSignature
open Advanced RoutineContract

private def routine? (source : String) : Option Routine := do
  let .ok (.routine r) := Advanced.parse source | none
  return r

private def classify (s : String) : Option (String × List (String × Bool)) := do
  let r ← routine? s
  let p ← RoutineContract.SQLSignature.certify? s r
  return (p.failure.code, (p.first :: p.rest).map fun k => (k.ref.name,k.ref.array))

#guard classify "create function read_it(a payload) returns payload language sql as 'select $1'" ==
  some ("42704",[("payload",false),("payload",false)])
#guard classify "create function read_it(a payload[]) returns int language sql as 'select 1'" ==
  some ("42704",[("payload",true)])
#guard classify "create procedure test_row(inout v payload) language sql as 'select $1'" ==
  some ("42704",[("payload",false)])
#guard classify "create function absent.read_it(t absent.payload) returns int language sql as 'select 1'" ==
  some ("3F000",[("payload",false)])
#guard (classify "create function read_it(a integer) returns int language sql as 'select 1'").isNone
#guard (classify "create function read_it(a pg_class) returns int language sql as 'select 1'").isNone
#guard (classify "create function read_it(a void[]) returns int language sql as 'select 1'").isNone
#guard (classify "create function read_it(a anyarray) returns int language sql as 'select 1'").isNone
#guard (classify "create function read_it(a payload) returns int language plpgsql as 'begin return 1; end'").isNone
#guard (classify "create function read_it(a payload default null) returns int language sql as 'select 1'").isNone

private def origin (rhs : String) : Option String := do
  let r ← routine? ("create function test_row(a src) returns setof dst language sql as 'select * from dst where dst.a = " ++ rhs ++ "'")
  return (← SQLFilteredRows.plan? r).origin.label

#guard origin "$1.key" == some "positional"
#guard origin "a.key" == some "argument"
#guard origin "test_row.a.key" == some "routine"
#guard (origin "unrelated.a.key").isNone
#guard (origin "test_row.typo.key").isNone
#guard (origin "$2.key").isNone
#guard (origin "dst.key").isNone
#guard (origin "a.key limit 1").isNone

private def refusal (args result sql : String) : Option String := do
  let r ← routine? ("create function read_it(" ++ args ++ ") returns " ++ result ++
    " language sql as 'select " ++ sql ++ "'")
  return (← SQLParameterResult.refute? r).issue.label

#guard refusal "int" "int" "''nine''" == some "column-assignment"
#guard refusal "int" "bool" "$1" == some "column-assignment"
#guard refusal "int,out a int,out b text" "record" "$1+1" == some "projection-width"
#guard (refusal "int" "int" "$1").isNone
#guard (refusal "int" "bool" "$2").isNone
#guard (refusal "int" "bool" "$1 from unavailable").isNone
#guard (refusal "int,out a int,out b text" "record" "$1,''abc''").isNone
#guard (refusal "int,out a int,out b text" "record" "row($1,''abc'')").isNone

end SQLean.Tests.SQLSignature
