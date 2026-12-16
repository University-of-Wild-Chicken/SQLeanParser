import SQLean.PLpgSQL.CommandArguments

namespace SQLean.Tests.CommandFormatting
open PLpgSQL.CommandArguments

example : conversion 'I' none = some (.error .nullIdentifier) := rfl
example : conversion 'L' none = some (.ok "NULL") := rfl
example : conversion 's' none = some (.ok "") := rfl
#guard identifier "all" == "\"all\""
#guard identifier "has\"\"quotes" == "\"has\"\"\"\"quotes\""
#guard quotedLiteral "a'b" == "'a''b'"
#guard quotedLiteral "a\\b" == "E'a\\\\b'"

private def sample (input : String) : Option String := do
  let .ok result ← render #[some "a",some "b",some "c"] 0 .ordinary 4096 input.toList | none
  return String.ofList result

example : sample "%2$s%%%s %1$s%s" = some "b%c ab" := by decide
example : sample "%4$s" = none := by decide
example : sample "%0$s" = none := by decide
#guard sample "%*s" == none

#guard pad false 4 "λβ" 6 == some "  λβ"
#guard pad true 4 "λβ" 6 == some "λβ  "
#guard pad false (-4) "λβ" 6 == some "λβ  "
#guard pad false 4 "λβ" 5 == none
#guard pad false 2147483647 "x" 4096 == none
#guard sample "%-4s%2$3s" == some "a     b"

end SQLean.Tests.CommandFormatting
