import SQLean.AdvancedParser
import SQLean.InitialCatalog.Replication
import SQLean.ReplicationContract.Prerequisites

namespace SQLean.Tests.ReplicationPrerequisites
open Advanced ReplicationContract Prerequisites

private def verdict (sql : String) : String := Id.run do
  let .ok (.replicationDDL cmd) := Advanced.parse sql | return "parse"
  return ((exclude? cmd).map (tag ·.why)).getD "open"

private def outcome (s : State) (sql : String) : String := Id.run do
  let .ok (.replicationDDL cmd) := Advanced.parse sql | return "parse"
  match transition s cmd with
  | .ok _ => return "00000"
  | .error (.invalid code) => return code
  | .error (.outside _) => return "external"

private def empty := InitialCatalog.Replication.fresh
private def sub : Subscription :=
  {name := "sub",owner := empty.actor,connection := "dbname=offline",publications := ["a"],
    slotName := none,enabled := false,binary := false,syncing := false,passwordRequired := true}
private def localState : State :=
  {empty with subscriptions := [sub],publications := [{name := "p",owner := empty.actor,allTables := false}]}
private def other : State := {localState with superuser := false,actor := "other",ownedRoles := ["other"]}

private def globalPublication : State :=
  {localState with publications := [{name := "p",owner := empty.actor,allTables := true}]}

#guard wellFormed localState
#guard outcome globalPublication "ALTER PUBLICATION p ADD TABLES IN SCHEMA missing" == "3F000"
#guard outcome globalPublication "ALTER PUBLICATION p ADD TABLES IN SCHEMA public" == "55000"
#guard outcome globalPublication "ALTER PUBLICATION p ADD TABLE missing" == "55000"
#guard verdict "CREATE PUBLICATION p WITH (unknown)" == "option"
#guard verdict "ALTER PUBLICATION p SET (unknown)" == "option"
#guard verdict "ALTER PUBLICATION p SET (publish='insert')" == "open"
#guard verdict "ALTER PUBLICATION p ADD TABLE t WHERE (DEFAULT)" == "default_filter"
#guard verdict "ALTER PUBLICATION p ADD TABLE t WHERE (flag)" == "open"
#guard verdict "CREATE SUBSCRIPTION sub CONNECTION 'missing' PUBLICATION a,a" == "connection"
#guard verdict "CREATE SUBSCRIPTION sub CONNECTION 'dbname=offline' PUBLICATION a" == "open"
#guard verdict "ALTER SUBSCRIPTION sub SET (unknown)" == "option"
#guard verdict "ALTER SUBSCRIPTION sub ADD PUBLICATION b,b" == "publications"
#guard verdict "ALTER SUBSCRIPTION sub DROP PUBLICATION a,a" == "publications"
#guard verdict "ALTER SUBSCRIPTION sub SET PUBLICATION b,b" == "publications"
#guard verdict "ALTER SUBSCRIPTION sub SET (streaming='parallel')" == "open"
#guard verdict "ALTER SUBSCRIPTION sub SKIP (lsn=NONE)" == "open"
#guard outcome empty "CREATE PUBLICATION p WITH (unknown)" == "42601"
#guard outcome localState "CREATE PUBLICATION p WITH (unknown)" == "42710"
#guard outcome empty "ALTER PUBLICATION p SET (unknown)" == "42704"
#guard outcome other "ALTER PUBLICATION p SET (unknown)" == "42501"
#guard outcome localState "ALTER PUBLICATION p SET (unknown)" == "42601"
#guard outcome empty "ALTER SUBSCRIPTION sub ENABLE" == "42704"
#guard outcome localState "ALTER SUBSCRIPTION sub ENABLE" == "55000"
#guard outcome localState "ALTER SUBSCRIPTION sub REFRESH PUBLICATION WITH (unknown)" == "55000"
#guard outcome localState "ALTER SUBSCRIPTION sub ADD PUBLICATION b WITH (unknown)" == "42601"
#guard outcome localState "ALTER SUBSCRIPTION sub ADD PUBLICATION b,b" == "42710"
#guard outcome localState "ALTER SUBSCRIPTION sub ADD PUBLICATION a" == "42710"
#guard outcome localState "ALTER SUBSCRIPTION sub DROP PUBLICATION a" == "42P17"
#guard outcome localState "ALTER SUBSCRIPTION sub ADD PUBLICATION b" == "55000"
#guard outcome localState "ALTER SUBSCRIPTION sub ADD PUBLICATION b WITH (refresh=false)" == "00000"
#guard outcome localState "ALTER SUBSCRIPTION sub CONNECTION 'missing'" == "42601"
#guard outcome localState "CREATE SUBSCRIPTION sub CONNECTION 'missing' PUBLICATION a" == "42710"
#guard outcome localState "CREATE SUBSCRIPTION sub CONNECTION 'missing' PUBLICATION a WITH (unknown)" == "42601"
#guard outcome localState "DROP SUBSCRIPTION sub" == "00000"
#guard outcome {localState with subscriptions := [{sub with slotName := some "offline_slot"}]}
  "ALTER SUBSCRIPTION sub ENABLE" == "external"
#guard compact "{\"tables\":[]}"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"replicationState\":{}}"

end SQLean.Tests.ReplicationPrerequisites
