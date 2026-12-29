import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.DDLContract.StorageProperties
import SQLean.StatementContract

namespace SQLean.Tests.IdentitySequenceOptions
open Advanced DDLContract.TableStorage

private def definition (sql : String) : Option (List IdentityOption) := do
  let .createTable c ← (Advanced.parse sql).toOption | none
  let [.column _ [⟨none,.identity true opts,[]⟩]] := c.options.declarations | none
  return opts

#guard definition "CREATE TABLE t(x int GENERATED ALWAYS AS IDENTITY (SEQUENCE NAME public.\"a.b\" CACHE +4 NO MAXVALUE UNLOGGED))" ==
  some [.sequenceName ["public","a.b"],.cache 4,.maximum none,.logged false]
#guard definition "CREATE TABLE t(x int GENERATED ALWAYS AS IDENTITY (START -1 INCREMENT BY -2 RESTART WITH -5 MINVALUE -20 CYCLE))" ==
  some [.start (-1),.increment (-2),.restart (some (-5)),.minimum (some (-20)),.cycle true]
#guard definition "CREATE TABLE t(x int GENERATED ALWAYS AS IDENTITY (CACHE 1.5))" ==
  some [.numericLiteral .cache "1.5"]

private def settings := identityParameters .smallint
  [.start 4,.restart (some 6),.cache 7,.cycle true,.maximum (some 50)]
#guard settings.legal && settings.start == 4 && settings.last == 6 && !settings.called &&
  settings.cache == 7 && settings.max == 50 && settings.cycle
#guard !(identityParameters .smallint [.maximum (some 32768)]).legal
#guard !(identityParameters .integer [.cache 0]).legal

open SessionGucContract SessionGucContract.Identity

example (request : Named cmd) (before : legal s = true) (ok : ready s = true)
    (forbidden : request.allowed s = false) : ¬ Nonempty (Certificate s cmd) := by
  intro cert
  have permit := ((request.iff_success before ok .supplied).mp cert).2
  simp [forbidden] at permit

#guard (namedAssignment? (.special .localScope (.role "reader"))).isSome
#guard (namedAssignment? (.special .session (.authorization (some "reader")))).isSome
#guard (namedAssignment? (.special .implicit (.role "none"))).isNone

end SQLean.Tests.IdentitySequenceOptions
