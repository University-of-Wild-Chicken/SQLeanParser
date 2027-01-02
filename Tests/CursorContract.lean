import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced CursorContract

private def cursor (sql : String) : IO CursorCommand := do
  let .cursor c ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
  return c

private def step (s : State) (sql : String) := do
  let cmd ← cursor sql
  let c ← expectOk sql ((CursorContract.check .basicV37 [] [] (some s) cmd).mapError reprStr)
  return (c.after, c.output)

private def openingTables : Catalog :=
  [{name := "items",columns := [{name := "id",type := ⟨.int,[]⟩,nullable := some false}]}]

private def conditional (text : String) : Option State := do
  let ctx : StatementContract.Context := {catalog := openingTables}
  let parsed ← (StatementContract.parsePostgreSQL ctx text).toOption
  let ⟨.cursor (.declare decl),_,evidence⟩ := parsed.typed | none
  let plan : Opening.Plan .basicV37 openingTables [] decl := evidence
  return plan.witness.after

def cursorContractTests : IO Unit := do
  let active : State := ⟨.active, false, []⟩
  let idle : State := ⟨.idle, false, []⟩
  let readOnly : State := ⟨.active, true, []⟩
  let tabs := openingTables ++
    [{name := "counts",columns := [{name := "id",type := ⟨.int,[]⟩,nullable := some false}]}]
  let ties := " ORDER BY id FETCH FIRST 2 ROWS WITH TIES"
  let joined := "SELECT * FROM items JOIN counts USING (id)"
  for body in ["SELECT * FROM items" ++ ties, joined, joined ++ ties] do
    let query := "DECLARE d CURSOR FOR " ++ body
    let cmd ← cursor query
    let c ← expectOk query ((CursorContract.check .basicV37 tabs [] (some readOnly) cmd).mapError reprStr)
    SQLean.Tests.assert (c.after.readOnly && c.after.cursors.any (fun e =>
      e.position == .before && e.output.map (·.name) == ["id"])) query
  for body in ["SELECT * FROM items" ++ ties ++ " FOR SHARE", joined ++ " FOR UPDATE",
      "SELECT * FROM items ORDER BY (SELECT id FROM counts FOR UPDATE) FETCH FIRST 2 ROWS WITH TIES",
      "SELECT * FROM items JOIN (SELECT * FROM counts FOR UPDATE) c USING (id)"] do
    let .declare d ← cursor ("DECLARE d CURSOR FOR " ++ body) | throw (IO.userError body)
    SQLean.Tests.assert (!readOnlyShape d.query) body
  for (mods,hold) in [("WITH HOLD",true),("WITHOUT HOLD",false)] do
    let query := "DECLARE d NO SCROLL CURSOR " ++ mods ++ " FOR SELECT id FROM items"
    let some unbound := conditional query | throw (IO.userError query)
    let declaration ← cursor query
    let live ← expectOk query ((CursorContract.check .basicV37 openingTables [] (some active) declaration).mapError reprStr)
    SQLean.Tests.assert (live.after == unbound && live.output.isEmpty &&
        unbound.cursors.any (fun e => e.position == .before && e.scrollable == some false &&
          e.output.map (·.name) == ["id"]) &&
        (finishTransaction unbound true).cursors.length == (if hold then 1 else 0) &&
        (finishTransaction unbound false).cursors.isEmpty) query
    let bound : StatementContract.Context := {catalog := openingTables,cursorState := some unbound}
    match StatementContract.parsePostgreSQL bound query with
    | .error (.typed (.contract (.invalid d))) => SQLean.Tests.assert (d.code == "cursor_duplicate") query
    | _ => throw (IO.userError "conditional opening hid a duplicate name")
  let sql := "DECLARE U&\"cu\\0072\" BINARY ASENSITIVE SCROLL CURSOR WITH HOLD FOR SELECT 7 AS id"
  let cmd ← cursor sql
  SQLean.Tests.assert ((← cursor (renderPostgres (.cursor cmd))) == cmd) sql
  let (opened, noFields) ← step active sql
  SQLean.Tests.assert (noFields.isEmpty && opened.cursors.head?.any (fun e => e.declaration.name == "cur" &&
    e.scrollable == some true && e.position == .before && !e.committed)) "opening cursor"
  let committed := finishTransaction opened true
  SQLean.Tests.assert (committed.transaction == .idle && committed.cursors.head?.any (·.committed)) "held cursor after commit"
  SQLean.Tests.assert ((finishTransaction opened false).cursors.isEmpty &&
    (finishTransaction {committed with transaction := .active} false).cursors == committed.cursors) "rollback lifetime"
  let (ordinary, _) ← step active "DECLARE x CURSOR WITHOUT HOLD FOR SELECT 2 AS n"
  SQLean.Tests.assert ((finishTransaction ordinary true).cursors.isEmpty) "transaction-local cursor after commit"
  let (fromIdle, _) ← step idle sql
  SQLean.Tests.assert (fromIdle == committed) "standalone held cursor"
  for spelling in ["FETCH cur", "FETCH FROM cur", "FETCH NEXT IN cur", "FETCH PRIOR cur", "FETCH FIRST cur", "FETCH LAST cur",
      "FETCH ABSOLUTE -2 cur", "FETCH RELATIVE +3 cur", "FETCH 0x10 cur", "FETCH 1_0 FROM cur", "FETCH ALL cur",
      "FETCH FORWARD cur", "FETCH FORWARD ALL cur", "FETCH BACKWARD cur", "FETCH BACKWARD -0b1 cur", "FETCH BACKWARD ALL cur"] do
    let c ← cursor spelling
    SQLean.Tests.assert ((← cursor (renderPostgres (.cursor c))) == c) spelling
    let (_, descriptor) ← step committed spelling
    SQLean.Tests.assert (descriptor.map (·.name) == ["id"] && descriptor.head?.any (fun c => c.type.base == .int32)) spelling
  let (moved, cols) ← step committed "MOVE FORWARD ALL cur"
  SQLean.Tests.assert (cols.isEmpty && moved.cursors.head?.any (fun e => e.position == .after)) "MOVE ALL"
  let (rewound, _) ← step moved "MOVE BACKWARD ALL cur"
  SQLean.Tests.assert (rewound.cursors.head?.any (fun e => e.position == .before)) "MOVE BACKWARD ALL"
  let (closed, _) ← step moved "CLOSE cur"
  SQLean.Tests.assert (closed.cursors.isEmpty) "CLOSE one"
  let (allClosed, _) ← step moved "CLOSE ALL"
  SQLean.Tests.assert (allClosed.cursors.isEmpty) "CLOSE ALL"
  let (forward, _) ← step active "DECLARE c NO SCROLL CURSOR FOR VALUES (1),(2)"
  let _ ← step forward "MOVE BACKWARD ALL c"
  let _ ← step forward "FETCH ABSOLUTE 0 c"
  let _ ← step forward "FETCH 0 c"
  let (advanced, _) ← step forward "FETCH FIRST c"
  let _ ← step advanced "MOVE BACKWARD 0 c"
  SQLean.Tests.assert (advanced.cursors.head?.any (·.rowNumber == some 1)) "FETCH FIRST on VALUES"
  let (second, _) ← step advanced "FETCH ABSOLUTE 2 c"
  SQLean.Tests.assert (second.cursors.head?.any (·.rowNumber == some 2)) "forward absolute movement"
  let (past, _) ← step second "FETCH ABSOLUTE 3 c"
  SQLean.Tests.assert (past.cursors.head?.any (·.position == .after)) "past result"
  let _ ← step past "FETCH ABSOLUTE 4 c"
  let (empty, _) ← step active "DECLARE e NO SCROLL CURSOR FOR SELECT 1 WHERE FALSE"
  let (atEnd, _) ← step empty "FETCH NEXT e"
  let _ ← step atEnd "FETCH ABSOLUTE 2 e"
  let cases := [(second, "FETCH ABSOLUTE 2 c", "cursor_no_scroll"),
    (past, "FETCH ABSOLUTE 3 c", "cursor_no_scroll"),
    (atEnd, "FETCH ABSOLUTE 1 e", "cursor_no_scroll"), (idle, "DECLARE x CURSOR FOR SELECT 1", "cursor_transaction"),
    (active, "DECLARE x ASENSITIVE INSENSITIVE CURSOR FOR SELECT 1", "cursor_options"),
    (active, "DECLARE x NO SCROLL SCROLL CURSOR FOR SELECT 1", "cursor_options"),
    (opened, sql, "cursor_duplicate"), (closed, "FETCH cur", "cursor_missing"), (closed, "CLOSE cur", "cursor_missing"),
    (forward, "FETCH BACKWARD 0 c", "cursor_no_scroll"), (forward, "FETCH LAST c", "cursor_no_scroll"),
    (advanced, "FETCH 0 c", "cursor_no_scroll"),
    ({forward with transaction := .failed}, "CLOSE ALL", "cursor_failed_transaction")]
  for (s, text, code) in cases do
    let c ← cursor text
    match CursorContract.check .basicV37 [] [] (some s) c with
    | .error (.invalid d) | .error (.unsupported d) => SQLean.Tests.assert (d.code == code) text
    | _ => throw (IO.userError text)
  for text in [sql,"FETCH NEXT FROM cur","MOVE FORWARD 1 IN cur","CLOSE ALL"] do
    expectError text (Advanced.parseSQLite text)
  let inventory : Portals.Inventory := ⟨true,false,[⟨"c",false⟩]⟩
  let ctx : StatementContract.Context := {cursorPortals := some inventory}
  for text in ["CLOSE c","MOVE NEXT c","FETCH RELATIVE 1 c"] do
    let _ ← expectOk text ((StatementContract.parsePostgreSQL ctx text).mapError reprStr)
  for text in ["FETCH PRIOR c","FETCH FIRST c","CLOSE missing"] do
    expectError text (StatementContract.parsePostgreSQL ctx text)
  let _ ← expectOk "universal close" ((StatementContract.parsePostgreSQL {} "CLOSE ALL").mapError reprStr)
  expectError "failed transaction" (StatementContract.parsePostgreSQL {transactionState := .failed {}} "CLOSE ALL")
  let control : TransactionControlContract.State := ⟨.failed,"postgres",[],[],[],[],[],[]⟩
  expectError "aborted control" (StatementContract.parsePostgreSQL {transactionControl := some control} "CLOSE ALL")
  let ordinary := "DECLARE c CURSOR FOR SELECT count(*)"
  let missing : StatementContract.Context := {}
  let registered := {missing with transactionControl := some {control with transaction := .idle}}
  match StatementContract.parsePostgreSQL registered ordinary with
  | .error (.typed (.contract (.invalid d))) => SQLean.Tests.assert (d.code == "postgresql.25P01") ordinary
  | _ => throw (IO.userError "idle cursor without a transaction")
  for (input, text) in [(missing, ordinary), (registered, "DECLARE c CURSOR WITH HOLD FOR SELECT 1")] do
    match StatementContract.parsePostgreSQL input text with
    | .error (.typed (.contract (.unsupported _))) => pure ()
    | _ => throw (IO.userError text)
  expectError "missing cursor state" (CursorContract.check .basicV37 [] [] none cmd)
  return ()

end SQLean.Tests
