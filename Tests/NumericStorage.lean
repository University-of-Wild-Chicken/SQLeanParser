import SQLean.Assurance

namespace SQLean.Tests.NumericStorage
open SelectContract

private def numeric (s : String) := LiteralInput.classify (.numeric []) s
#guard numeric "0e1073741823" == .accepted
#guard numeric "0e1073741824" == .refused "22003"
#guard numeric "0e-16383" == .accepted
#guard numeric "0e-16384" == .refused "22003"
#guard numeric "1.0e-16383" == .refused "22003"
#guard numeric "+.1e131072" == .accepted
#guard numeric "1.e+0131071" == .accepted
#guard numeric "-.1E131073" == .refused "22003"
#guard numeric "00001.0e131071" == .accepted
#guard numeric "00001.0e131072" == .refused "22003"
#guard numeric "0.0001e131075" == .accepted
#guard numeric "0.0001e131076" == .refused "22003"
#guard numeric "1E-0000000000000000000000000000000000000000000000000000016383" == .accepted
#guard numeric "0E99999999999999999999999999999999999999999999" == .refused "22003"
#guard numeric "1e-" == .refused "22P02"

private def refused (expr : String) : Bool := Id.run do
  let .ok q := Advanced.parseQuery ("SELECT " ++ expr) | return false
  let .invalid d := Assurance.checkContract .basicV37 [] [] q | return false
  let .rejected e := Assurance.checkExpanded [] [] q | return false
  return d.code == "postgresql.22003" && e.code == d.code

#guard refused "1e131072"
#guard refused "has_table_privilege((1e200000 + 1)::integer, 'x')"
#guard refused "has_table_privilege(1e-16384::integer, 'x')"
#guard refused "has_table_privilege(0e-200000, 'x')"

end SQLean.Tests.NumericStorage
