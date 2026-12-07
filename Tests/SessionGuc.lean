import SQLean.StatementContract
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SessionGucContract

private def baseValue (s : String) : SessionGucContract.Value := ⟨s,false⟩

private def setting (name vartype text : String) : Entry :=
  {name,context := "user",vartype,min := 0,max := 0,unit := "",enums := [],
   listInput := false,listQuote := false,showAll := true,resetAll := true,readRestricted := false,
   description := none,current := baseValue text,onCommit := baseValue text,onRollback := baseValue text,reset := baseValue text}

private def settings : State :=
  {phase := "active",snapshotTaken := false,recovery := false,authenticated := "reader",
   roles := [⟨"reader",false,false,[],[],[]⟩],entries := [setting "role" "string" "none",
    setting "session_authorization" "string" "reader",setting "application_name" "string" "psql"],
   allSettings := false,closedNames := ["example.checked"],reservedPrefixes := [],quoteKeywords := [],timeZones := []}

private def guc (s : String) : IO GucCommand := do
  let .guc c ← expectOk s (Advanced.parse s) | throw (IO.userError s!"expected SET/SHOW/RESET: {s}")
  return c

example (c : Certificate before cmd) : transition before cmd = .ok c.output := c.step

def sessionGucTests : IO Nat := do
  for sql in ["SET userland.name TO 1, -2, 3.25, 'a'", "SET LOCAL work_mem FROM CURRENT",
      "SET TIME ZONE INTERVAL '4:10' HOUR TO MINUTE", "RESET \"Custom\".thing", "SHOW SESSION AUTHORIZATION",
      "SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY, NOT DEFERRABLE","SET XML OPTION CONTENT",
      "SET LOCAL \"Local\".level = 1", "SET NAMES", "SET TIME ZONE -1.5"] do
    let cmd ← guc sql
    let rendered := Advanced.renderPostgres (.guc cmd)
    SQLean.Tests.assert (cmd == (← guc rendered)) s!"Setting command lost information: {rendered}"
  for sql in ["SET LOCAL application_name TO 'inside'", "SET application_name TO 'outside'",
              "RESET application_name","SHOW application_name"] do
    let cmd ← guc sql
    let c ← expectOk sql ((SessionGucContract.check settings cmd).mapError reprStr)
    let some e := c.output.state.entries.find? (·.name == "application_name") | throw (IO.userError "lost entry")
    SQLean.Tests.assert (e.onRollback == baseValue "psql") "session rollback value changed"
    if cmd matches .assign .localScope .. then
      SQLean.Tests.assert (e.current.display == "inside" && e.onCommit == baseValue "psql") "SET LOCAL leaked through commit"
    if cmd matches .show _ then
      SQLean.Tests.assert (c.output.rows == [[some "psql"]] && c.output.columns == [("application_name",false)]) "incorrect SHOW output"
  expectError "multiple statements" (Advanced.parse "SHOW ALL; SELECT 1")
  expectError "unregistered setting" (SessionGucContract.check settings (.show "unregistered"))
  expectError "SET in failed block" (SessionGucContract.check {settings with phase := "failed"} (.show "application_name"))
  let cmd ← guc "SET example.checked TO 7"
  let c ← expectOk "custom placeholder" ((SessionGucContract.check settings cmd).mapError reprStr)
  SQLean.Tests.assert (c.output.state.entries.any (fun e => e.name == "example.checked" && e.current.display == "7"))
    "missing custom session variable"
  let _ ← expectOk "public session dispatch" ((StatementContract.check {sessionSettings := some settings} (.guc cmd)).mapError reprStr)
  return 19

end SQLean.Tests
