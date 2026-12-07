import SQLean.GucContract.Checker
import SQLean.GucContract.Json
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced GucContract

example (key : Names "ENABLE_SEQSCAN" .seqscan) (off : accepts "Fa" false = true) : Transition {} (.set .session "ENABLE_SEQSCAN" (some "Fa"))
    {current := {seqscan := false}} none "SET" :=
  .set rfl (by decide) key (.literal off)

example (s : State) (h : s.autocommit = true) (key : Names "enable_hashjoin" .hashjoin) :
    Transition s (.reset "enable_hashjoin") {s with current := s.current.put .hashjoin s.reset.hashjoin} none "RESET" :=
  .reset h key

def gucContractTests : IO Nat := do
  let mut s : State := {reset := {seqscan := false}}
  for (sql, expected) in [
      ("SET SESSION enable_seqscan = 01", true),
      ("SET LOCAL enable_seqscan TO off", true),
      ("RESET enable_seqscan", false),
      ("SET enable_seqscan TO 'Ye'", true),
      ("SET enable_seqscan TO DEFAULT", false),
      ("SHOW \"ENABLE_SEQSCAN\"", false)] do
    let .guc cmd ← expectOk sql (Advanced.parse sql) | throw (IO.userError "expected a GUC")
    let rendered ← expectOk sql (Advanced.parse (Advanced.renderPostgres (.guc cmd)))
    SQLean.Tests.assert (rendered == .guc cmd) "GUC round-trip changed command"
    let c ← expectOk sql ((GucContract.check s cmd).mapError reprStr)
    s := c.after
    SQLean.Tests.assert (s.current.seqscan == expected) "session GUC state mismatch"
    SQLean.Tests.assert (s.reset.seqscan == false) "setter overwrote effective reset value"
    if cmd matches .show _ then
      SQLean.Tests.assert (c.result == some ("enable_seqscan","off") &&
        c.output == [⟨"enable_seqscan", ⟨.text, false⟩, some .databaseDefault⟩]) "incorrect SHOW result"
  expectError "ambiguous Boolean prefix" (GucContract.check s (.set .implicit "enable_seqscan" (some "o")))
  expectError "unregistered setting" (GucContract.check s (.show "search_path"))
  expectError "inside transaction" (GucContract.check {s with autocommit := false} (.reset "enable_hashjoin"))
  expectError "exhausted" (GucContract.check s (.show "enable_seqscan") 0)
  let copied ← expectOk "GUC JSON" (GucContract.decode (GucContract.encode s).compress)
  SQLean.Tests.assert (copied == s) "saved settings differ"
  return 11

end SQLean.Tests
