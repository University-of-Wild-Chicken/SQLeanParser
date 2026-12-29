import SQLean.AdvancedParser
import SQLean.InitialCatalog.PublisherEntry

namespace SQLean.Tests.PublisherEntry
open InitialCatalog.PublisherEntry

private def admitted (sql : String) : Bool := Id.run do
  let .ok stmt := Advanced.parse sql | return false
  let some c := check? "replication.catalog" stmt | return false
  let p := c.plan
  return p.createSlot && p.enabled && p.copyData && !p.binary && !p.runAsOwner &&
    p.slotName == some p.subscription && p.connectionKey == some "dbname" && p.port.isNone

private def outside (sql : String) (reason := "replication.catalog") : Bool := Id.run do
  let .ok stmt := Advanced.parse sql | return false
  return (check? reason stmt).isNone

#guard admitted "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing password=synthetic_only' PUBLICATION remote"
#guard admitted "CREATE SUBSCRIPTION demo CONNECTION 'password=example dbname=other' PUBLICATION remote,second"
#guard admitted "CREATE SUBSCRIPTION another_2 CONNECTION 'dbname=offline_2 password=marker.3' PUBLICATION other"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x password=y' PUBLICATION a,a"
#guard outside "CREATE SUBSCRIPTION \"InvalidSlot\" CONNECTION 'dbname=x password=y' PUBLICATION a"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x password=y' PUBLICATION remote WITH (connect=false)"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x password=y' PUBLICATION remote WITH (create_slot=false)"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x password=y' PUBLICATION remote WITH (binary=true)"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x password=y' PUBLICATION remote" "replication.options"
#guard outside "ALTER SUBSCRIPTION demo CONNECTION 'dbname=x password=y'"
#guard outside "CREATE SUBSCRIPTION demo CONNECTION 'dbname=x' PUBLICATION remote"
#guard !acceptedKeys "password=marker"
#guard !acceptedKeys "dbname=x password="
#guard !acceptedKeys "dbname=x password='quoted input'"
#guard !acceptedKeys "dbname=x password=marker host=other"
#guard !acceptedKeys "dbname=x dbname=y password=marker"
#guard !acceptedKeys "dbname=x password=marker password=other"
#guard !acceptedKeys "dbname=x password=marker port=123"
#guard !acceptedKeys "dbname=x passfile=test"
#guard !acceptedKeys "dbname=x password=abc\\ def"
#guard !acceptedKeys "service=test password=abc"
#guard !acceptedKeys "dbname=postgresql://example password=abc"
#guard !acceptedKeys "dbname=x password=abc=def"
#guard !acceptedKeys "dbname=x Password=abc"
#guard !acceptedKeys "dbname=x  password=marker"

end SQLean.Tests.PublisherEntry
