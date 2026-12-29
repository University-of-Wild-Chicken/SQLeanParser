import SQLean.AdvancedParser
import SQLean.TriggerContract.Prerequisites

namespace SQLean.Tests.TriggerPrerequisites
open Advanced TriggerContract Prerequisites

private def verdict (events suffix : String) : String := Id.run do
  let sql := s!"CREATE TRIGGER trig {events} ON t {suffix} EXECUTE FUNCTION handler()"
  let .ok (.createTrigger c) := Advanced.parse sql | return "parse"
  return ((exclude? c).map (fun e => e.why.tag)).getD "open"

#guard verdict "INSTEAD OF INSERT" "" == "timing"
#guard verdict "INSTEAD OF INSERT" "FOR EACH ROW" == "open"
#guard verdict "INSTEAD OF UPDATE OF x" "FOR EACH ROW" == "timing"
#guard verdict "INSTEAD OF UPDATE" "FOR EACH ROW WHEN (true)" == "timing"
#guard verdict "BEFORE TRUNCATE" "FOR EACH ROW" == "timing"
#guard verdict "BEFORE TRUNCATE" "" == "open"
#guard verdict "BEFORE UPDATE OF x, y, x" "" == "repeated_column"
#guard verdict "BEFORE UPDATE OF x, y" "" == "open"
#guard verdict "BEFORE INSERT" "REFERENCING NEW TABLE AS n" == "transition"
#guard verdict "AFTER INSERT" "REFERENCING NEW TABLE AS n" == "open"
#guard verdict "AFTER INSERT" "REFERENCING OLD TABLE AS o" == "transition"
#guard verdict "AFTER DELETE" "REFERENCING NEW TABLE AS n" == "transition"
#guard verdict "AFTER UPDATE" "REFERENCING NEW ROW AS n" == "transition"
#guard verdict "AFTER UPDATE" "REFERENCING OLD TABLE o NEW TABLE n" == "open"
#guard verdict "AFTER UPDATE" "REFERENCING OLD TABLE a NEW TABLE a" == "transition"
#guard verdict "AFTER UPDATE" "REFERENCING OLD TABLE a OLD TABLE b" == "transition"
#guard verdict "AFTER UPDATE OF x" "REFERENCING OLD TABLE a" == "transition"
#guard verdict "AFTER UPDATE OR DELETE" "REFERENCING OLD TABLE o" == "transition"
#guard verdict "AFTER TRUNCATE" "REFERENCING OLD TABLE o" == "transition"
#guard verdict "BEFORE INSERT" "WHEN (1.25)" == "numeric_predicate"
#guard verdict "BEFORE INSERT" "WHEN (NOT x)" == "statement_column"
#guard verdict "BEFORE INSERT" "FOR EACH ROW WHEN (NOT new.x)" == "open"
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"triggerState\":{}}"
#guard !compact "{\"tables\":[],\"tableNamespace\":{}}"

end SQLean.Tests.TriggerPrerequisites
