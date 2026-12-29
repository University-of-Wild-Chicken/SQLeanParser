import SQLean.SchemaCreation.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.SchemaCreation
open Advanced SQLean.SchemaCreation SchemaContract

private def empty := "{\"tables\":[]}"

private def plan (sql : String) (catalog := empty) : Option Plan := do
  let .ok (.createSchema cmd) := parse sql | none
  return (← check? catalog cmd).proof.plan

private def before : Context :=
  ⟨["alice","bob"],"alice","bob",true,["alice"],[⟨"busy","bob"⟩]⟩

#guard (plan "CREATE SCHEMA \"S 1\"").any fun p =>
  p.name == some "S 1" && p.vacant before &&
  p.after before == ⟨"S 1","bob"⟩ :: before.namespaces
#guard (plan "CREATE SCHEMA AUTHORIZATION CURRENT_ROLE").any fun p =>
  p.name.isNone && p.target before == "bob" && decide (p.owner = .currentRole)
#guard (plan "CREATE SCHEMA AUTHORIZATION SESSION_USER").any fun p =>
  p.name.isNone && p.target before == "alice" && decide (p.owner = .sessionUser)
#guard (plan "CREATE SCHEMA AUTHORIZATION \"current_user\"").any fun p =>
  p.name.isNone && p.target before == "current_user" && decide (p.owner = .named "current_user")
#guard (plan "CREATE SCHEMA IF NOT EXISTS busy AUTHORIZATION alice").any fun p =>
  p.guarded && !p.vacant before && p.owner.resolve before == "alice" && p.after before == before.namespaces
#guard (plan "CREATE SCHEMA busy AUTHORIZATION alice").any fun p => !p.guarded && !p.vacant before
#guard (plan "CREATE SCHEMA visible AUTHORIZATION pg_monitor").isSome
#guard (plan "CREATE SCHEMA IF NOT EXISTS pg_secret").isNone
#guard (plan "CREATE SCHEMA AUTHORIZATION pg_monitor").isNone
#guard (plan "CREATE SCHEMA AUTHORIZATION \"none\"").isNone
#guard (plan "CREATE SCHEMA s AUTHORIZATION \"public\"").isNone
#guard (plan "CREATE SCHEMA s CREATE TABLE t(i int)").isNone
#guard (plan "CREATE SCHEMA s" "{\"tables\":[],\"rawModeVariables\":[]}").isSome
#guard (plan "CREATE SCHEMA s" "{\"tables\":[],\"rawModeVariables\":[\"x\"]}").isNone
#guard (plan "CREATE SCHEMA s" "{\"tables\":[],\"schemaState\":{}}").isNone
#guard (plan "CREATE SCHEMA s" "{\"tables\":[{\"name\":\"t\",\"columns\":[]}]}").isNone
#guard (plan "CREATE SCHEMA s" "{}").isNone

end SQLean.Tests.SchemaCreation
