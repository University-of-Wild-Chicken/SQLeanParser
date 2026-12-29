import SQLean.AdvancedParser
import SQLean.InitialCatalog.PublisherAnalysis

namespace SQLean.Tests.PublisherAnalysis
open InitialCatalog.PublisherAnalysis

private def verdict (sql : String) (reason := "replication.catalog") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some r := check? reason stmt | return "outside"
  match r.decision with
  | .missing _ state _ _ => return state
  | .registered row _ => return String.intercalate "," (row.keys.map Keyword.label)

#guard verdict "CREATE SUBSCRIPTION candidate CONNECTION 'host=a port=1' PUBLICATION example WITH (connect=false)" == "host,port"
#guard verdict "CREATE SUBSCRIPTION candidate CONNECTION 'port=65536' PUBLICATION example WITH (connect=false)" == "port"
#guard verdict "CREATE SUBSCRIPTION demo CONNECTION 'password=synthetic_only' PUBLICATION remote WITH (connect=false)" == "password"
#guard verdict "CREATE SUBSCRIPTION demo CONNECTION 'user=test host=a.example port=0' PUBLICATION remote WITH (binary=true,connect=false)" == "user,host,port"
#guard verdict "CREATE SUBSCRIPTION demo CONNECTION 'dbname=missing password=synthetic_only' PUBLICATION remote" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p WITH (connect=true)" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p WITH (connect=false,enabled=true)" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p WITH (connect=false,create_slot=true)" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p WITH (connect=false,connect=false)" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p,p WITH (connect=false)" == "outside"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'host=a port=1' PUBLICATION p WITH (connect=false)" "replication.state" == "outside"
#guard (keys? "user=a dbname=test password=example").isSome
#guard (keys? "user=a user=b").isNone
#guard (keys? "password='quoted value'").isNone
#guard (keys? "port=1-2").isNone
#guard (keys? "host=a unknown=value").isNone
#guard (keys? "service=test").isNone
#guard (keys? "passfile=demo").isNone
#guard (keys? "host=example\\ value").isNone
#guard verdict "ALTER SUBSCRIPTION candidate CONNECTION 'host=other'" == "42704"
#guard verdict "ALTER SUBSCRIPTION candidate SET (run_as_owner=true,streaming=parallel)" == "42704"
#guard verdict "ALTER SUBSCRIPTION candidate SET (streaming=maybe)" == "outside"
#guard verdict "ALTER PUBLICATION p ADD TABLE pg_temp.absent" == "42704"
#guard verdict "CREATE PUBLICATION p FOR TABLE information_schema.absent" == "42P01"
#guard verdict "CREATE PUBLICATION q FOR TABLE information_schema.sql_features" == "outside"
#guard verdict "CREATE PUBLICATION q FOR TABLE pg_catalog.absent" == "outside"

end SQLean.Tests.PublisherAnalysis
