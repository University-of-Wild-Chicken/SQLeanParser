import SQLean.ClosedObjectTarget.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.ClosedObjectTargets
open ClosedObjectTarget

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"

/-- True marks a successful skip. False means the missing parent precludes a write. -/
private def result? (source sql : String) : Option Bool := do
  match ← (Advanced.parse sql).toOption with
  | .objectRename cmd => return (← rename? source cmd).skipped
  | .securityLabel cmd => let _ ← label? source cmd; return false
  | .commentOn cmd =>
    let details ← CommentContract.Prerequisites.inspect? source cmd
    let _ ← comment? details
    return false
  | .catalogObject cmd => let _ ← parent? source cmd; return false
  | _ => none

#guard result? empty "ALTER INDEX IF EXISTS t RENAME TO t" == some true
#guard result? empty "ALTER TABLE IF EXISTS t RENAME COLUMN a TO b" == some true
#guard result? empty "ALTER TABLE IF EXISTS public.t RENAME COLUMN a TO b" == none
#guard result? empty "ALTER POLICY IF EXISTS p ON t RENAME TO q" == some false
#guard result? empty "ALTER TABLE ONLY t RENAME CONSTRAINT a TO b" == some false
#guard result? present "ALTER TABLE ONLY t RENAME CONSTRAINT a TO b" == none
#guard result? present "ALTER INDEX IF EXISTS t RENAME TO t" == none
#guard result? empty "ALTER INDEX IF EXISTS pg_type_oid_index RENAME TO t" == none
#guard result? empty "ALTER RULE a ON pg_description RENAME TO b" == none
#guard result? empty "SECURITY LABEL ON COLUMN public.t.a IS 'secret'" == some false
#guard result? present "SECURITY LABEL ON COLUMN public.t.a IS 'secret'" == none
#guard result? empty "SECURITY LABEL ON COLUMN postgres.public.t.a IS 'secret'" == none
#guard result? empty "SECURITY LABEL ON ROLE t IS 'secret'" == none
#guard result? empty "COMMENT ON COLUMN public.t.a IS NULL" == some false
#guard result? present "COMMENT ON COLUMN public.t.a IS NULL" == none
#guard result? empty "COMMENT ON DATABASE t IS NULL" == none
#guard result? empty "COMMENT ON CONSTRAINT f ON t IS NULL" == some false
#guard result? empty "COMMENT ON CONSTRAINT f ON DOMAIN t IS NULL" == none
#guard result? empty "COMMENT ON TRIGGER tr ON public.t IS NULL" == some false
#guard result? present "COMMENT ON RULE r ON public.t IS NULL" == none
#guard result? empty "COMMENT ON RULE r ON pg_temp.t IS NULL" == none
#guard result? "{\"tables\":[],\"rawModeVariables\":[]}" "COMMENT ON TABLE t IS NULL" == some false
#guard result? "{\"tables\":[],\"securityLabelState\":{}}" "SECURITY LABEL ON TABLE t IS NULL" == none

end SQLean.Tests.ClosedObjectTargets
