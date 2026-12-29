import SQLean.AdvancedParser
import SQLean.PrivilegeCall.Checker

namespace SQLean.Tests.PrivilegeCall
open Advanced SQLean.PrivilegeCall SelectContract

private def choice (sql : String) : Option (Option Nat) := do
  let q ← (parseQuery sql).toOption
  let c ← check? "{\"tables\":[]}" (.query q)
  return c.signature.map Signature.procedure

#guard choice "SELECT pg_has_role(NULL, NULL)" == some (some 2709)
#guard choice "SELECT has_table_privilege('role',42,'x')" == some (some 1923)
#guard choice "SELECT has_table_privilege(1::smallint,'t','x')" == some (some 1924)
#guard choice "SELECT pg_catalog.has_column_privilege(1::oid, NULL, 'x')" == some (some 3022)
#guard choice "SELECT has_column_privilege('3'::pg_catalog.oid, 1::smallint, 'x')" == some (some 3023)
#guard choice "SELECT has_column_privilege('t', 1, 'x')" == some none
#guard choice "SELECT has_parameter_privilege(123, 'set')" == some none
#guard choice "SELECT private.pg_has_role('r', 'member')" == none
#guard choice "SELECT pg_has_role('r', 'member') FROM src" == none
#guard choice "SELECT has_table_privilege('08'::pg_catalog.oid,'x')" == none
#guard choice "SELECT has_table_privilege(NULLIF('1'::pg_catalog.oid, '1'), 'x')" == some (some 1927)
#guard choice "SELECT has_table_privilege(NULLIF('1', 1::pg_catalog.oid), 'x')" == some (some 1927)
#guard choice "SELECT has_table_privilege(NULLIF(1::pg_catalog.oid, '08'), 'x')" == none
#guard choice "SELECT has_table_privilege(1e5::integer,'x')" == some (some 1927)
#guard choice "SELECT has_table_privilege(1e200000::integer,'x')" == none
#guard choice "SELECT has_table_privilege((1e200000+1)::integer,'x')" == none
#guard choice "SELECT has_table_privilege(1e-200000,'x')" == none
#guard LiteralInput.classify (.catalogAtom .oid) "0xFFFFFFFF" == .accepted
#guard LiteralInput.classify (.catalogAtom .oid) "-0x80000000" == .accepted
#guard LiteralInput.classify (.catalogAtom .oid) "037777777777" == .accepted
#guard LiteralInput.classify (.catalogAtom .oid) "+040000000000" == .refused "22003"
#guard LiteralInput.classify (.catalogAtom .oid) "08" == .refused "22P02"
#guard LiteralInput.classify (.catalogAtom .oid) "0b10" == .outside
#guard LiteralInput.classify (.catalogAtom .oid) "18446744073709551615" == .outside

end SQLean.Tests.PrivilegeCall
