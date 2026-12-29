import SQLean.ReplicationContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced ReplicationContract

example (c : Certificate state cmd) : transition c.before cmd = .ok c.after := c.step

#guard disconnectedConnOK "host=first host=second host=last"
#guard disconnectedConnOK "port=5432"
#guard !connOK "host=publisher"
#guard !disconnectedConnOK "port=0"
#guard !disconnectedConnOK "port=65536"
#guard !disconnectedConnOK "host=first host="
#guard !disconnectedConnOK "host=a password=x"
#guard !disconnectedConnOK "host=a port=1"
#guard !disconnectedConnOK "requiressl=1"

private def sample : ReplicationContract.State := {
  actor := "owner", superuser := true, databaseCreate := true, mayCreateSubscription := true,
  ownedRoles := ["owner"], database := "db", schemas := ["app"], usableSchemas := ["app"],
  searchPath := ["app"], currentSchema := some "app", publications := [], subscriptions := [],
  relations := [⟨⟨"app","docs"⟩,true,true,[⟨"id",false,true,false,none⟩,⟨"ok",true,true,false,none⟩]⟩]}

private def parseReplication (sql : String) : IO ReplicationDDL := do
  let .replicationDDL cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
  let rendered := renderPostgres (.replicationDDL cmd)
  let ast ← expectOk rendered (Advanced.parse rendered)
  SQLean.Tests.assert (ast == .replicationDDL cmd) rendered
  return cmd

def replicationTests : IO Nat := do
  let mut st := sample
  for sql in ["CREATE PUBLICATION p FOR TABLE ONLY docs(ok,id) WHERE (ok)",
      "ALTER PUBLICATION p SET TABLE docs WHERE (id IS NULL), TABLES IN SCHEMA CURRENT_SCHEMA",
      "ALTER PUBLICATION p SET (publish_via_partition_root=1, publish='update,delete')",
      "CREATE SUBSCRIPTION s CONNECTION '' PUBLICATION absent WITH (connect=false,slot_name=NONE)",
      "ALTER SUBSCRIPTION s ADD PUBLICATION another WITH (refresh=false)",
      "ALTER SUBSCRIPTION s SET (binary=true)", "DROP SUBSCRIPTION s"] do
    let cmd ← parseReplication sql
    let cert ← expectOk sql ((check (some st) cmd 1024).mapError reprStr)
    st := cert.after
  SQLean.Tests.assert (st.subscriptions.isEmpty && st.publications.length == 1 && st.publications.head!.viaRoot)
    "incorrect database-local replication postcondition"
  for sql in ["CREATE PUBLICATION p", "ALTER PUBLICATION p SET (publish_via_partition_root='1')",
      "CREATE PUBLICATION arbitrary FOR TABLE docs WHERE (id + 1 > 2)",
      "CREATE SUBSCRIPTION other CONNECTION '' PUBLICATION remote",
      "CREATE SUBSCRIPTION other CONNECTION '' PUBLICATION remote WITH (connect=false,create_slot=true)"] do
    expectError sql (check (some st) (← parseReplication sql) 1024)
  let cmd ← parseReplication "CREATE PUBLICATION missing"
  expectError "missing inventory" (check none cmd 1024)
  expectError "replication fuel" (check (some st) cmd 0)
  return 15

end SQLean.Tests
