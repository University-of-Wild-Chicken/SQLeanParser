import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced RoutineDropContract

private def emptyState : State where
  names := {
    owners := {
      database := "app", actor := "reader", sessionUser := "reader"
      roles := [⟨"reader",false,true,true,false,[],[]⟩]
      searchPath := ["public"], usableSchemas := ["public"], objects := []}
    members := [], relations := [], signatures := []}
  columns := []
  additional := []
  closed := []
  dependencies := []
  pinned := []
  temporarySchema := none

example (c : Certificate s cmd) : transition s cmd = .ok c.output := c.step

def routineDropCatalogTests : IO Nat := do
  for src in ["DROP PROCEDURE app.p(OUT txt text, x IN integer, IN OUT z text)",
      "DROP FUNCTION app.f, app.g()", "DROP FUNCTION IF EXISTS f(SETOF row_t.c%TYPE) CASCADE",
      "DROP ROUTINE f(IN t int ARRAY[2]), g(int[3][]) RESTRICT","DROP FUNCTION bad[1:3].*",
      "DROP FUNCTION f(NUMERIC(3,-2))","DROP FUNCTION f(postgres.pg_catalog.numeric(8,-3))",
      "DROP FUNCTION f(public.custom(1+2))"] do
    let cmd ← expectOk src (Advanced.parse src)
    let again ← expectOk src (Advanced.parse (Advanced.renderPostgres cmd))
    SQLean.Tests.assert (cmd == again) s!"routine target round trip: {src}"
    expectError "SQLite routine removal" (Advanced.parseSQLite src)
  let .routineRemoval group ← expectOk "multiple targets" (Advanced.parse "DROP ROUTINE IF EXISTS a, b()")
    | throw (IO.userError "expected a routine target list")
  let c ← expectOk "missing targets" ((RoutineDropContract.check emptyState group).mapError reprStr)
  SQLean.Tests.assert (c.output.targets == [none,none] && c.output.removed.isEmpty && c.output.after == emptyState)
    "IF EXISTS changed a missing target"
  let _ ← expectOk "public dispatch" ((StatementContract.check {routineDropState := some emptyState} (.routineRemoval group)).mapError reprStr)
  let .routineRemoval bad ← expectOk "grammar action" (Advanced.parse "DROP ROUTINE absent, bad.*")
    | throw (IO.userError "expected invalid routine name")
  let .error (.invalid d) := RoutineDropContract.checkRegistered none bad 100
    | throw (IO.userError "missing check_func_name diagnosis")
  SQLean.Tests.assert (d.code == "postgresql.42601") "catalog lookup preceded parse action"
  for src in ["DROP TYPE r.shade[], \"odd type\" CASCADE", "DROP DOMAIN IF EXISTS public.fee, x RESTRICT",
      "DROP EXTENSION IF EXISTS plpgsql, \"Mixed Case\"", "DROP TABLE r.a, r.b, missing CASCADE",
      "DROP INDEX CONCURRENTLY IF EXISTS r.i", "DROP FOREIGN TABLE r.remote, r.remote2",
      "DROP MATERIALIZED VIEW r.costs CASCADE", "DROP TYPE SETOF postgres.pg_catalog.int4",
      "DROP SEQUENCE public.s, t CASCADE", "DROP TEXT SEARCH DICTIONARY ns.a, ns.b",
      "DROP TRIGGER IF EXISTS \"A\" ON app.t", "DROP SCHEMA IF EXISTS a,b",
      "DROP PUBLICATION pub1, pub2 RESTRICT", "DROP ACCESS METHOD IF EXISTS am"] do
    let cmd ← expectOk src (Advanced.parse src)
    let again ← expectOk src (Advanced.parse (Advanced.renderPostgres cmd))
    SQLean.Tests.assert (cmd == again) s!"object target round trip: {src}"
    expectError "SQLite object removal" (Advanced.parseSQLite src)
  let .objectRemoval objects ← expectOk "ordered object targets" (Advanced.parse "DROP TYPE IF EXISTS a, b, a")
    | throw (IO.userError "expected object deletion")
  let closed : ObjectDropContract.State := {graph := emptyState, closedNames := [("pg_type","a"),("pg_type","b")]}
  let c ← expectOk "negative name evidence" ((ObjectDropContract.check (some closed) objects).mapError reprStr)
  SQLean.Tests.assert (c.output.targets == [none,none,none] && c.output.after == closed) "guarded missing type list"
  let _ ← expectOk "public object deletion" ((StatementContract.check {objectDropState := some closed} (.objectRemoval objects)).mapError reprStr)
  let .error (.unsupported _) := ObjectDropContract.check (some {closed with closedNames := []}) objects
    | throw (IO.userError "uncertified name absence was accepted")
  let .objectRemoval index ← expectOk "concurrent index" (Advanced.parse "DROP INDEX CONCURRENTLY r.i")
    | throw (IO.userError "expected index drop")
  let .error (.invalid reason) := ObjectDropContract.check (some {closed with inTransactionBlock := true}) index
    | throw (IO.userError "concurrent index removal inside a transaction was accepted")
  SQLean.Tests.assert (reason.code == "postgresql.25001") "concurrent deletion transaction precondition"
  return 53

end SQLean.Tests
