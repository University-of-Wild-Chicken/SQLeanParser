import SQLean.SchemaMoveContract.Partial

namespace SQLean.Tests.TemporaryMoves
open SchemaMoveContract

private def ordinaryType : Object :=
  {(default : Object) with catalog := "pg_type", schema := some "app", name := "t"}
private def aliasType : Object := { ordinaryType with implicitArray := true }
private def fn : Object := { ordinaryType with catalog := "pg_proc" }

#guard tempVerdict ordinaryType true true == some "0A000"
#guard tempVerdict aliasType true true == some "42809"
#guard tempVerdict aliasType false false == some "42501"
#guard tempVerdict ordinaryType true false == none
#guard tempVerdict fn false true == some "0A000"
#guard tempVerdict fn false false == none

private def withPath (path : List Name) : State :=
  { (default : State) with catalog.inventory.owners.searchPath := path }
#guard inactiveTemp (withPath ["pg_catalog","public"])
#guard !inactiveTemp (withPath ["public"])
#guard !inactiveTemp (withPath ["pg_temp","pg_catalog"])
#guard !inactiveTemp (withPath ["pg_catalog","pg_temp_5"])
#guard match resolve (withPath ["pg_catalog"]) (.typePath false ["pg_temp","t"]) with
  | .error (.sql "3F000") => true
  | _ => false
#guard match resolve (withPath ["pg_temp_8","pg_catalog"]) (.typePath false ["pg_temp","t"]) with
  | .error .outside => true
  | _ => false

example (r : Partial.Checked source cmd) (eq : r.Agrees s)
    (h : r.result = .refused false code) : ¬ Nonempty (Certificate (some s) cmd) :=
  r.excludes eq h

end SQLean.Tests.TemporaryMoves
