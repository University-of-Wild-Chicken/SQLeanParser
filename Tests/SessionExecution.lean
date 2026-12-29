import SQLean.AdvancedParser
import SQLean.InitialCatalog.SessionExecution

namespace Tests.SessionExecution
open SQLean SQLean.Advanced SQLean.InitialCatalog.SessionExecution

private def block (sql : String) : Option PLProgram := do
  let .doBlock p ← (Advanced.parse ("DO $$BEGIN " ++ sql ++ "; END$$")).toOption | none
  return p

private def emptyCommand (expr : String) : Bool :=
  (block ("EXECUTE " ++ expr)).any (fun p => (setting? p).isSome)

#guard emptyCommand "current_setting('application_name')"
#guard emptyCommand "pg_catalog.current_setting('APPLICATION_NAME')"
#guard !emptyCommand "public.current_setting('application_name')"
#guard !emptyCommand "current_setting('search_path')"
#guard !emptyCommand "current_setting('application_name', true)"
#guard !emptyCommand "current_setting('application_name') USING 1"
#guard !emptyCommand "current_setting('application_name'); RAISE EXCEPTION 'later'"

private def portal (name : String) : Option String := do
  let .doBlock p ← (Advanced.parse ("DO $$DECLARE c refcursor; v int; BEGIN OPEN c FOR SELECT 1; c := '" ++
    name ++ "'; FETCH c INTO v; END$$")).toOption | none
  return (← (← portal? p).val.issue).code

#guard portal "missing" == some "postgresql.34000"
#guard portal "<unnamed portal 1>" == none

end Tests.SessionExecution
