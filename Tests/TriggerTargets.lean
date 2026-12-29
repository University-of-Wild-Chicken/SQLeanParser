import SQLean.TriggerContract.TargetLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.TriggerTargets
open TriggerContract.TargetLookup

private def empty := "{\"tables\":[]}"
private def present := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"x\",\"type\":\"int\"}]}]}"
private def trigger (rel : String) :=
  s!"CREATE TRIGGER a BEFORE INSERT ON {rel} FOR EACH ROW EXECUTE FUNCTION f()"
private def pair :=
  "CREATE CONSTRAINT TRIGGER a AFTER UPDATE ON t FROM u FOR EACH ROW EXECUTE PROCEDURE f()"

private def absent (source sql : String) : Option String := do
  let .createTrigger c ← (Advanced.parse sql).toOption | none
  return (← exclude? source c).relation.name

#guard absent empty (trigger "t") == some "t"
#guard absent empty (trigger "public.t") == some "t"
#guard absent empty (trigger "\"Firing table\"") == some "Firing table"
#guard absent present (trigger "other.t") == none
#guard absent present (trigger "t") == none
#guard absent present (trigger "u") == some "u"
#guard absent empty pair == some "t"
#guard absent present pair == some "u"
#guard absent present "CREATE TRIGGER a AFTER INSERT ON t EXECUTE FUNCTION missing()" == none
#guard absent empty (trigger "pg_description") == none
#guard absent empty (trigger "pg_temp.t") == none
#guard absent empty (trigger "information_schema.t") == none
#guard absent empty (trigger "postgres.public.t") == none
#guard absent "{\"tables\":[],\"rawModeVariables\":[]}" (trigger "t") == some "t"
#guard absent "{\"tables\":[],\"triggerState\":{}}" (trigger "t") == none
#guard absent "{\"tables\":[],\"other\":true}" (trigger "t") == none

end SQLean.Tests.TriggerTargets
