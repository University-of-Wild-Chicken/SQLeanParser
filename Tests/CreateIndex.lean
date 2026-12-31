import SQLean.IndexDefinitionContract.Spec
import SQLean.IndexContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.SchemaJson
import Tests.Support

namespace SQLean.Tests
open Advanced IndexContract

#guard (IndexDefinitionContract.keyClass "hash" .name none).toOption == some "name_ops"
#guard (IndexDefinitionContract.keyClass "hash" .int32 (some ["pg_catalog","int4_ops"])).toOption == some "int4_ops"
#guard (IndexDefinitionContract.keyClass "hash" .name (some ["int4_ops"])).toOption.isNone
#guard (IndexDefinitionContract.keyClass "hash" .int32 (some ["oid_ops"])).toOption == some "oid_ops"
#guard (IndexDefinitionContract.keyClass "hash" .json none).toOption.isNone

def createIndexTests : IO Nat := do
  let catalog ← expectOk "index fixture" (decodeCatalogJson "{\"tables\":[{\"schema\":\"public\",\"exposeUnqualified\":true,\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"int\"},{\"name\":\"b\",\"type\":\"text\"},{\"name\":\"j\",\"type\":\"json\"}]}]}")
  let initial : IndexContract.State := ⟨[], []⟩
  let parseIndex := fun (sql : String) => do
    let .createIndex cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    return cmd
  let checkIndex := fun (cmd : CreateIndex) =>
    expectOk "index definition" ((IndexContract.check .basicV37 catalog (some initial) cmd).mapError reprStr)
  let name := "CREATE UNIQUE INDEX ON ONLY public.t USING btree (a DESC NULLS LAST, a ASC) INCLUDE (b,b) NULLS NOT DISTINCT"
  let cmd ← parseIndex name
  let cert ← checkIndex cmd
  SQLean.Tests.assert (cert.created && cert.requested.name == "t_a_a1_b_b1_idx" && cert.requested.includes == ["b","b"] &&
    cert.afterTables.head?.any (fun table => table.uniqueKeys == [["a"]] && table.namedKeys.isEmpty)) name
  SQLean.Tests.assert ((← parseIndex (Advanced.renderPostgres (.createIndex cmd))) == cmd) "index round trip"
  expectError "SQLite PostgreSQL indexing clauses" (Advanced.parseSQLite name)
  let conditional ← parseIndex "CREATE INDEX IF NOT EXISTS t_a_a1_b_b1_idx ON t(b)"
  let skip ← expectOk "skip" ((IndexContract.check .basicV37 cert.afterTables (some cert.after) conditional).mapError reprStr)
  SQLean.Tests.assert (!skip.created && skip.after == cert.after && skip.afterTables == cert.afterTables) "index skip changed definition"
  let collation ← checkIndex (← parseIndex "CREATE INDEX ix ON t(b COLLATE \"C\" pg_catalog.text_ops DESC)")
  SQLean.Tests.assert (collation.requested.keys == [⟨"b","text_ops",some "C",true,true⟩]) "index metadata"
  for (sql, code) in [("CREATE INDEX ix ON t(j)", "index_opclass"), ("CREATE INDEX ix ON t(z)", "index_column"),
      ("CREATE INDEX ix ON t(a COLLATE \"C\")", "index_collation"), ("CREATE INDEX ix ON t(a) INCLUDE (z)", "index_column"),
      ("CREATE INDEX ix ON bad(a)", "index_relation"), ("CREATE INDEX ix ON t(a unknown_ops)", "index_key"),
      ("CREATE INDEX CONCURRENTLY ix ON t(a)", "index_concurrent"), ("CREATE INDEX ix ON t USING hash(a)", "index_method")] do
    let form ← parseIndex sql
    match IndexContract.check .basicV37 catalog (some initial) form with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == code) sql
    | _ => throw (IO.userError sql)
  for sql in ["CREATE INDEX ix ON t((a+1))", "CREATE INDEX ix ON t(a) WHERE a>1", "CREATE INDEX ix ON t(a) TABLESPACE place"] do
    let .indexDefinition definition ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    SQLean.Tests.assert ((Advanced.parse (Advanced.renderPostgres (.indexDefinition definition))).toOption == some (.indexDefinition definition)) sql
  expectError "missing index state" (IndexContract.check .basicV37 catalog none cmd)
  return 17

end SQLean.Tests
