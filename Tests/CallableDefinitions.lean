import SQLean.CallableDefinitionContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support
namespace SQLean.Tests
open Advanced CallableDefinitionContract

example (c : CallableDefinitionContract.Certificate state cmd) : Transition c.before cmd c.after := c.transition

def callableDefinitionTests : IO Nat := do
  let commands := ["CREATE OPERATOR app.%% (LEFTARG = integer, RIGHTARG = integer, FUNCTION = int4pl)",
    "CREATE AGGREGATE app.total(IN i integer) (SFUNC=int4pl, STYPE=integer, INITCOND='0')",
    "CREATE AGGREGATE app.total(BASETYPE=integer,SFUNC=int4pl,STYPE=int4)",
    "CREATE OR REPLACE AGGREGATE app.ord(ORDER BY numeric) (STYPE=numeric,SFUNC=numeric_add)",
    "CREATE AGGREGATE app.rr(VARIADIC \"any\" ORDER BY VARIADIC \"any\") (hypothetical)",
    "CREATE OPERATOR app.## (LEFTARG = SETOF bigint, FUNCTION = factorial)"]
  for sql in commands do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .callableDefinition c := stmt | throw (IO.userError sql)
    let rendered ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (stmt == rendered) sql
    SQLean.Tests.assert ((check none c) matches .error (.unsupported _)) "callable snapshot required"
  return commands.length
end SQLean.Tests
