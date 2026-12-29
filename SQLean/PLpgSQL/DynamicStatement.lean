import SQLean.PLpgSQL.RuntimeSQL

namespace SQLean.PLpgSQL.DynamicStatement

/-- Admit one bounded command only. The PostgreSQL grammar and reduction
checks must agree with the typed parser before a specialized judgment can
use the AST. A semicolon is allowed only as a trailing terminator. -/
def parse? (sql : String) : Option Advanced.Statement := do
  let trimmed := sql.trimAscii.toString
  let cmd := if trimmed.endsWith ";" then (trimmed.dropEnd 1).toString else trimmed
  guard (sql.utf8ByteSize ≤ 4096 && !cmd.contains ';' && !cmd.contains (Char.ofNat 0))
  let tree ← (PostgresGrammar.parse cmd).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  (Advanced.parse cmd).toOption

end SQLean.PLpgSQL.DynamicStatement
