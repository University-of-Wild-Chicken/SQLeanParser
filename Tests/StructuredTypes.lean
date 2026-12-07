import SQLean.StructuredTypeContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support
namespace SQLean.Tests
open Advanced StructuredTypeContract

example (c : StructuredTypeContract.Certificate state cmd) : Transition c.before cmd c.after := c.step

def structuredTypeTests : IO Nat := do
  let commands := ["CREATE TYPE r AS RANGE (SUBTYPE = integer)",
    "CREATE TYPE app.textrange1 AS RANGE (subtype=text,collation=\"C\")",
    "CREATE TYPE app.r AS RANGE (subtype=text, subtype_opclass=pg_catalog.text_ops, multirange_type_name=app.m)",
    "CREATE TYPE app.c AS (a integer, b varchar(7) COLLATE pg_catalog.\"C\")",
    "CREATE TYPE c AS (a text COLLATE \"C\", b text COLLATE app.test0)"]
  for sql in commands do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .structuredType cmd := stmt | throw (IO.userError sql)
    let rendered ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (stmt == rendered) sql
    SQLean.Tests.assert ((check none cmd) matches .error (.unsupported _)) "structured type snapshot required"
  return commands.length
end SQLean.Tests
