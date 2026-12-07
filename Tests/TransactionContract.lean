import SQLean.TransactionContract
import SQLean.TransactionRendering
import SQLean.API
import Tests.Support

namespace SQLean.Tests
open Advanced TransactionContract

example : Transition {} .idle (.begin .start [.isolation .serializable, .readOnly true])
    (.active {current := ⟨.serializable, true, false⟩}) "START TRANSACTION" [] [] :=
  .start (.cons (.isolation (Or.inr ⟨rfl, rfl⟩)) (.cons (.readOnly (Or.inl rfl)) .nil))

private def samples : List (String × TransactionStatement) := [
  ("BEGIN", .begin .begin []),
  ("/* hello */ START TRANSACTION ISOLATION LEVEL READ UNCOMMITTED READ WRITE",
    .begin .start [.isolation .readUncommitted, .readOnly false]),
  ("BEGIN WORK READ ONLY, DEFERRABLE NOT DEFERRABLE, ISOLATION LEVEL REPEATABLE READ",
    .begin .begin [.readOnly true, .deferrable true, .deferrable false, .isolation .repeatableRead]),
  ("COMMIT WORK AND NO CHAIN", .commit false), ("END TRANSACTION AND CHAIN", .commit true),
  ("ABORT TRANSACTION AND CHAIN", .rollback true), ("ROLLBACK WORK", .rollback false),
  ("SAVEPOINT U&\"t!0042\" UESCAPE '!'", .savepoint "tB"),
  ("RELEASE SAVEPOINT", .release "savepoint"), ("RELEASE SAVEPOINT \"select\"", .release "select"),
  ("ROLLBACK TRANSACTION TO SAVEPOINT", .rollbackTo "savepoint"),
  ("ROLLBACK WORK TO SAVEPOINT release", .rollbackTo "release")]

private def executeControl (state : State) (sql : String) : IO State := do
  let .transaction cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError "wrong AST")
  let cert ← expectOk sql (check {} state cmd)
  have _ := empty_output_and_parameters cert.valid
  return cert.after

def transactionContractTests : IO Nat := do
  for (sql, command) in samples do
    let ast ← expectOk sql (parseStatement sql)
    SQLean.Tests.assert (ast == .extended (.transaction command)) sql
    let rendered ← expectOk sql (TransactionRendering.check command)
    have _ := rendered.roundTrip
  let invalidSql := ["BEGIN READ", "BEGIN, READ ONLY", "BEGIN READ ONLY,", "BEGIN READ ONLY,, READ WRITE",
    "START WORK", "START", "ABORT TO x", "ROLLBACK TO select", "SAVEPOINT left",
    "COMMIT AND", "COMMIT NO CHAIN", "RELEASE x y", "BEGIN; COMMIT", "PREPARE TRANSACTION 1", "ROLLBACK PREPARED", "COMMIT PREPARED extra"]
  for sql in invalidSql do expectError sql (Advanced.parse sql)
  for sql in ["COMMIT PREPARED 'id'","ROLLBACK PREPARED 'λ'","PREPARE TRANSACTION 'a''b'"] do
    let .twoPhase c ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
    SQLean.Tests.assert ((Advanced.parse (Advanced.renderPostgres (.twoPhase c))).toOption == some (.twoPhase c)) sql
  let mut state ← executeControl .idle "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY, READ WRITE"
  for sql in ["SAVEPOINT a", "SAVEPOINT b", "SAVEPOINT a", "SAVEPOINT c", "ROLLBACK TO a", "RELEASE a"] do
    state ← executeControl state sql
  let .active b := state | throw (IO.userError "missing active block")
  SQLean.Tests.assert (b.savepoints.map (·.name) == ["b","a"]) "incorrect shadowing or release"
  let recovered ← executeControl (.failed b) "ROLLBACK TO a"
  let .active saved := recovered | throw (IO.userError "savepoint recovery stayed failed")
  SQLean.Tests.assert (saved.savepoints.map (·.name) == ["a"]) "rollback target not retained"
  let chained ← executeControl (.failed b) "END WORK AND CHAIN"
  SQLean.Tests.assert (chained == .active {current := b.current}) "empty chained transaction expected"
  let afterSnapshot : State := .active {current.readOnly := true, snapshotTaken := true}
  let bad : List (State × TransactionStatement) := [
    (.idle, .commit true), (.idle, .rollback true), (.idle, .savepoint "x"), (.failed b, .savepoint "x"),
    (.failed b, .release "a"), (.failed b, .begin .begin []), (state, .release "no"),
    (state, .savepoint ""), (state, .rollbackTo "A"),
    (afterSnapshot, .begin .begin [.isolation .serializable]), (afterSnapshot, .begin .start [.readOnly false]),
    (afterSnapshot, .begin .begin [.deferrable false]), (state, .begin .start [.deferrable true])]
  for (before, cmd) in bad do expectError (reprStr cmd) (check {} before cmd)
  let _ ← executeControl afterSnapshot "BEGIN ISOLATION LEVEL READ COMMITTED READ ONLY"
  expectError "unrepresentable hand-built savepoint" (TransactionRendering.check (.savepoint ""))
  return samples.length + invalidSql.length + bad.length + 14

end SQLean.Tests
