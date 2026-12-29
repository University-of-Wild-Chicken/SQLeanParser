import SQLean.InitialCatalog.SessionQueries
import SQLean.AdvancedParser

namespace SQLean.Tests.SessionQueries
open InitialCatalog.SessionQueries

private inductive Answer where
  | ok (fields : List (String × Nat × Option String))
  | error (code : String)
  deriving BEq

private def outcome (source : String) (reason := "function_signature") :
    Option Answer := do
  let .ok (.query q) := Advanced.parse source | none
  let c ← check? reason q
  match c.result with
  | .ok cols => return .ok (cols.val.map fun (col,oid) => (col.name,oid,col.collation.map CollationId.label))
  | .error code => return .error code

private def pair := "SELECT pg_my_temp_schema(), current_schemas(true)"
private def predicate := some (Answer.ok [("?column?",16,none)])

#guard outcome pair == some (.ok [("pg_my_temp_schema",26,none),("current_schemas",1003,some "C")])
#guard outcome "SELECT pg_catalog.current_schemas(false) AS c, pg_catalog.pg_my_temp_schema() AS c" ==
  some (.ok [("c",1003,some "C"),("c",26,none)])
#guard outcome "SELECT current_setting('server_encoding'), current_database(), current_user" ==
  some (.ok [("current_setting",25,some "default"),("current_database",19,some "C"),("current_user",19,some "C")])
private def withText (v : String) :=
  outcome (pair ++ ", " ++ v ++ " AS db WHERE false ORDER BY 1")
private def collated := some (Answer.ok [
  ("pg_my_temp_schema",26,none),("current_schemas",1003,some "C"),("db",25,some "C")])
#guard withText "(SELECT 'x' COLLATE \"C\" FROM pg_database)" == collated
#guard withText "(SELECT datname::text FROM pg_database LIMIT 1)" == collated
#guard withText "current_setting(current_user,true)" == collated
#guard outcome ("SELECT pg_my_temp_schema()=0 AND current_database()='postgres' " ++
  "AND current_schemas(true)=ARRAY['pg_catalog','public']::name[]") == predicate
#guard outcome ("SELECT current_user='sqlean_test' AND pg_my_temp_schema()=0 " ++
  "AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)") == predicate
#guard outcome ("SELECT (SELECT count(*) FROM pg_database)>0 AND " ++
  "current_setting('server_version_num')='160015'") == predicate
#guard outcome ("SELECT NOT (current_database()='outside') OR pg_my_temp_schema() IS NULL") == predicate
#guard outcome "SELECT current_schemas(false), pg_my_temp_schema(7)" == some (.error "42883")
#guard outcome "SELECT current_schemas(), pg_my_temp_schema()" == some (.error "42883")
#guard outcome "SELECT current_database(1) WHERE false" == some (.error "42883")
#guard outcome "SELECT pg_my_temp_schema(), (SELECT oid,datname FROM pg_database) AS cols" == some (.error "42601")
#guard (outcome pair "relation_binding").isNone
#guard (outcome (pair ++ " FROM pg_class")).isNone
#guard outcome (pair ++ " ORDER BY 2 DESC, 1 LIMIT 1 OFFSET 0") == outcome pair
#guard outcome (pair ++ " ORDER BY 3") == some (.error "42P10")
#guard outcome (pair ++ " ORDER BY 0") == some (.error "42P10")
#guard (outcome (pair ++ " ORDER BY current_user")).isNone
#guard (outcome (pair ++ " LIMIT $1")).isNone
#guard (outcome (pair ++ " WHERE current_database()")).isNone
#guard (outcome "SELECT custom.pg_my_temp_schema(), current_schemas(false)").isNone
#guard (outcome "SELECT pg_my_temp_schema(), current_schemas($1)").isNone
#guard (outcome "SELECT current_database() AND pg_my_temp_schema(1)").isNone
#guard outcome "SELECT pg_my_temp_schema(), current_schemas(1)" == some (.error "42883")
#guard (outcome "SELECT pg_my_temp_schema()=current_schemas(true)").isNone

#guard descriptor 1000 == some (.array .bool)

private def collFor (argument : String) :=
  outcome ("SELECT pg_catalog.pg_collation_for(" ++ argument ++ ") AS result")
private def result (coll : String) := some (Answer.ok [("result",25,some coll)])

#guard collFor "current_user" == result "C"
#guard collFor "current_setting(current_database(), true)" == result "C"
#guard collFor "pg_collation_for(current_schemas(false))" == result "C"
#guard collFor "current_setting('pg_catalog'::name,true)" == result "C"
#guard collFor "current_setting(current_setting('server_version'),true)" == result "default"
#guard collFor "'setting_name'" == result "default"
#guard collFor "NULL" == result "default"
-- A valid descriptor does not guarantee that pg_collation_for can
-- evaluate its argument's collation at execution.
#guard collFor "pg_my_temp_schema()" == result "default"
#guard collFor "pg_collation_for(true)" == result "default"
#guard outcome ("SELECT pg_collation_for(current_setting(current_user,true)), " ++
  "pg_collation_for(current_setting(current_database(),true)), " ++
  "pg_collation_for(current_setting('server_version'))") == some (.ok [
    ("pg_collation_for",25,some "C"),("pg_collation_for",25,some "C"),
    ("pg_collation_for",25,some "default")])
#guard outcome "SELECT current_setting(current_database()), pg_collation_for(0)" ==
  some (.ok [("current_setting",25,some "C"),("pg_collation_for",25,some "default")])
#guard collFor "current_setting(current_schemas(true),true)" == some (.error "42883")
#guard collFor "current_setting(pg_my_temp_schema(),'bad')" == some (.error "42883")
#guard collFor "current_setting('server_version','bad')" == some (.error "22P02")
#guard collFor "current_schemas(current_schemas('bad'))" == some (.error "22P02")
#guard collFor "current_schemas(pg_my_temp_schema())" == some (.error "42883")
#guard (collFor "app.current_setting('setting')").isNone
#guard (collFor "current_setting($1)").isNone
#guard (outcome "SELECT pg_collation_for(current_setting(1)), $1").isNone
#guard (outcome "SELECT pg_collation_for(current_user) FROM pg_class").isNone
#guard (outcome "SELECT pg_collation_for(current_user)" "relation_binding").isNone

end SQLean.Tests.SessionQueries
