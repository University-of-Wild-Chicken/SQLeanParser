import SQLean.InitialCatalog.InstalledLanguage
import SQLean.AdvancedParser

namespace SQLean.Tests.InstalledLanguage
open InitialCatalog.InstalledLanguage

private def status (sql : String) : Option String := do
  let .ok (.handlerDDL cmd) := Advanced.parse sql | none
  return (← handler? cmd).issue.getD "00000"

#guard status "CREATE LANGUAGE plpgsql HANDLER plpgsql_call_handler" == some "42710"
#guard status "CREATE LANGUAGE plpgsql HANDLER plpgsql_call_handler VALIDATOR int4in" == some "42883"
#guard status "CREATE OR REPLACE LANGUAGE plpgsql HANDLER plpgsql_call_handler" == some "00000"
#guard status "CREATE LANGUAGE extra HANDLER plpgsql_call_handler" == none

private def stored (sql : String) : Option (Bool × Option String) := do
  let .ok (.catalogObject cmd) := Advanced.parse sql | none
  let c ← comment? cmd
  return (c.unchanged, c.after)

#guard stored "COMMENT ON LANGUAGE plpgsql IS 'PL/pgSQL procedural language'" ==
  some (true, some "PL/pgSQL procedural language")
#guard stored "COMMENT ON LANGUAGE sql IS ''" == some (false, none)
#guard stored "COMMENT ON LANGUAGE plpgsql IS NULL" == some (false, none)
#guard stored "COMMENT ON LANGUAGE extra IS NULL" == none

end SQLean.Tests.InstalledLanguage
