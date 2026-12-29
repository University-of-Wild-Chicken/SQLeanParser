import SQLean.PLpgSQL.DelayedCompilation

namespace Tests.PLDelayedCompilation
open SQLean SQLean.PLpgSQL.DelayedCompilation

private def exampleSource (header localType : String) : String :=
  "CREATE FUNCTION probe(" ++ header ++ ") RETURNS void LANGUAGE plpgsql AS $$DECLARE x " ++
  localType ++ "; BEGIN NULL; END$$"

private def result (src : String) := (check? src).map (fun c => c.2.late.issue.code)

#guard result (exampleSource "" "no_such_type") == some "postgresql.42704"
#guard result (exampleSource "" "absent%ROWTYPE") == some "postgresql.42P01"
#guard result (exampleSource "" "absent.i%TYPE") == some "postgresql.42601"
#guard result (exampleSource "" "int") == none
#guard result (exampleSource "missing_signature" "no_such_type") == none

end Tests.PLDelayedCompilation
