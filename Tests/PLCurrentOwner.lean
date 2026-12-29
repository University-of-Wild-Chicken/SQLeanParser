import SQLean.PLpgSQL.CurrentOwner

namespace SQLean.Tests.PLCurrentOwner
open PLpgSQL.CurrentOwner Advanced

#guard quote "postgres" == "postgres"
#guard quote "test_1" == "test_1"
#guard quote "1test" == "\"1test\""
#guard quote "select" == "\"select\""
#guard quote "My\"DB" == "\"My\"\"DB\""
#guard generated "pg one" "alice" == "ALTER DATABASE \"pg one\" OWNER TO alice"
#guard parse? (generated "db" "alice") == some ⟨"db",.owner (.named "alice")⟩
#guard parse? (generated "X\"y" "alice") == some ⟨"X\"y",.owner (.named "alice")⟩
#guard (parse? (generated "db" "alice" ++ "; SELECT 1")).isNone

private def body (text : String) (e := Advanced.Expr.contextValue .currentCatalog) :=
  PLProgram.executeSQL (.runtime (.call ["format"] [.literal (.text text),e])) [] .discard .done

#guard target? (body (template "alice")) == some "alice"
#guard (target? (body "ALTER DATABASE %s OWNER TO alice")).isNone
#guard (target? (body (template "alice") (.literal (.text "db")))).isNone
#guard (target? (body (template "current_user"))).isNone
#guard (target? (body (template "public"))).isNone
#guard (target? (body (template "alice; SELECT 1"))).isNone

end SQLean.Tests.PLCurrentOwner
