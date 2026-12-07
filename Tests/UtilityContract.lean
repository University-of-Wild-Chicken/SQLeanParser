import SQLean.UtilityContract
import SQLean.UtilityRendering
import SQLean.API
import Tests.Support

namespace SQLean.Tests
open Advanced

example : UtilityContract.Valid (.notify "x" (some "")) [] [] :=
  .notifyPayload (by decide) (by decide)

private def examples : List (String × UtilityStatement) := [
  ("/* outer /* nested */ ok */ LiStEn Name", .listen "name"),
  ("LISTEN \"a\"\"B\"", .listen "a\"B"),
  ("LISTEN ÖÉA", .listen "ÖÉa"),
  ("LISTEN U&\"a!0062\" UESCAPE '!'", .listen "ab"),
  ("UNLISTEN \"*\"", .unlisten (some "*")),
  ("UNLISTEN *", .unlisten none),
  ("NOTIFY \"select\"", .notify "select" none),
  ("NOTIFY temp, ''", .notify "temp" (some "")),
  ("NOTIFY notify, 'O''Brien' -- hi\n'🙂'", .notify "notify" (some "O'Brien🙂")),
  ("NOTIFY c, E'\\xC3\\xA9\\n'", .notify "c" (some "é\n")),
  ("NOTIFY c, $tag$x'$a$tag$", .notify "c" (some "x'$a")),
  ("NOTIFY c, U&'!D83D'\n'!DE00' UESCAPE '!'", .notify "c" (some "😀")),
  ("NOTIFY c, '$1 ? \\ '", .notify "c" (some "$1 ? \\ ")),
  ("CHECKPOINT;", .checkpoint), ("DISCARD ALL", .discard .all),
  ("DISCARD TEMP", .discard .temp), ("DISCARD TEMPORARY", .discard .temp),
  ("DISCARD PLANS", .discard .plans), ("DISCARD SEQUENCES", .discard .sequences)
]

def utilityContractTests : IO Nat := do
  let mut count := 0
  let clipped := String.ofList (List.replicate 62 'a')
  for (sql, expected) in examples ++ [
      ("LISTEN " ++ clipped ++ "é", .listen clipped),
      ("LISTEN " ++ clipped ++ "aé", .listen (clipped ++ "a")),
      ("LISTEN \"" ++ clipped ++ "éZ\"", .listen clipped)] do
    let stmt ← expectOk sql (SQLean.parseStatement sql)
    SQLean.Tests.assert (stmt == .extended (.utility expected)) s!"public utility AST changed: {sql}"
    let cert ← expectOk sql (UtilityContract.check expected)
    have _ := UtilityContract.empty_result_and_parameters cert.valid
    let rendered ← expectOk sql (UtilityRendering.check expected)
    have _ := rendered.roundTrip
    let checked ← expectOk sql (parseAndValidateAdvanced [] [] sql)
    SQLean.Tests.assert checked.result.outputTypes.isEmpty "utility command acquired output columns"
    expectError "SQLite utility command" (Advanced.parseSQLite sql)
    count := count + 1
  let negative := ["LISTEN", "LISTEN t.x", "LISTEN select", "NOTIFY left", "UNLISTEN **",
    "LISTEN \"\"", "NOTIFY x, NULL", "NOTIFY x, $1", "NOTIFY x, N'abc'",
    "NOTIFY x, X'AA'", "NOTIFY x, U&'\\D800'", "NOTIFY x, 'a' 'b'",
    "DISCARD", "DISCARD \"all\"", "DISCARD TRANSACTIONS", "CHECKPOINT WITH (IMMEDIATE)",
    "CHECKPOINT;;", "CHECKPOINT; LISTEN a"]
  for sql in negative do expectError sql (Advanced.parse sql)
  let full := String.ofList (List.replicate 3999 'é') ++ "a"
  let _ ← expectOk "7999 payload bytes" (UtilityContract.check (.notify "c" (some full)))
  expectError "8000 payload bytes" (UtilityContract.check (.notify "c" (some (full ++ "a"))))
  expectError "NUL in hand-built payload" (UtilityContract.check (.notify "c" (some "a\u0000")))
  expectError "overlength hand-built identifier" (UtilityContract.check (.listen (clipped ++ "é")))
  expectError "unrepresentable identifier roundtrip" (UtilityRendering.check (.listen (clipped ++ "é")))
  let catalog : Catalog := [{name := "maybe_temp", columns := []}]
  for sql in ["DISCARD TEMP", "DISCARD ALL"] do
    expectError "temporary state prevents catalog transition" (parseAndValidateAdvanced catalog [] sql)
  return count + negative.length + 7

end SQLean.Tests
