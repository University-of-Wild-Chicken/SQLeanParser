import SQLean.OperatorFamilyDefinitionContract.PrerequisiteJson
import SQLean.OperatorFamilyDefinitionContract.Spec
import SQLean.OpFamilyContract.Checker
import SQLean.OpFamilyContract.Json
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced OpFamilyContract

example (c : Certificate state cmd) : Transition c.before cmd c.after := c.step
example (c : Certificate state cmd) : legal c.after = true := c.outputValid

section
open OperatorFamilyDefinitionContract

example (cert : OperatorFamilyDefinitionContract.Certificate state types cmd) :
    ∃ method : Method, cert.before.methods.find? (·.name == cmd.method) = some method ∧ method.kind = "i" :=
  Prerequisites.methodRequired cert

example (cert : OperatorFamilyDefinitionContract.Certificate state types cmd)
    (bad : Prerequisites.defect cmd.change = some reason) : False :=
  Prerequisites.excludes bad cert

example (cert : OpFamilyContract.Certificate state cmd) (translated : ofLegacy cmd = some rich)
    (bad : Prerequisites.defect rich.change = some reason) : False :=
  Prerequisites.excludesLegacy translated bad cert

example : Prerequisites.defect (.add [.operator 1 ["~"] none none]) = some .operatorTypes := by decide
example : Prerequisites.defect (.drop true true false) = none := by decide

private def accessInventory : Access :=
  ⟨⟨"postgres",["public"],["public"],some "public",["f"]⟩,
    ["btree","heap","missing"],["btree"],["heap"]⟩

private def earlyDecision (m : Name) (change : OperatorFamilyChange) :=
  (accessInventory.decide? ⟨["absent","f"],m,change⟩).map (·.val)

private def lookupTests : IO Unit := do
  let cases : List (Name × OperatorFamilyChange × Option Access.Decision) := [
    ("missing",.createFamily,some (.reject "3F000")),
    ("missing",.drop false true false,some (.reject "42704")),
    ("heap",.drop false true false,some (.reject "55000")),
    ("btree",.drop true true false,some .skip),
    ("btree",.drop true false false,some (.reject "3F000")),
    ("unknown",.drop true true false,none)]
  for (method,change,expected) in cases do
    SQLean.Tests.assert (earlyDecision method change == expected) s!"operator family lookup for {method}"

end

def operatorFamilyTests : IO Nat := do
  lookupTests
  let raw ← IO.FS.readFile "fixtures/statement_families/operator-family-state.json"
  let some initial ← expectOk "operator families" (OpFamilyContract.decode raw) | throw (IO.userError "missing state")
  let mut s := initial
  for sql in ["CREATE OPERATOR FAMILY app.ints USING hash",
      "CREATE OPERATOR CLASS hints FOR TYPE int USING hash FAMILY ints AS OPERATOR 1 =, FUNCTION 1 pg_catalog.hashint4(integer)",
      "ALTER OPERATOR FAMILY ints USING hash ADD FUNCTION 2 (integer) pg_catalog.hashint4extended(integer,bigint)",
      "DROP OPERATOR CLASS app.hints USING hash", "DROP OPERATOR FAMILY ints USING hash"] do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .opFamily cmd := stmt | throw (IO.userError sql)
    let canonical ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (canonical == stmt) sql
    let c ← expectOk sql ((OpFamilyContract.check (some s) cmd).mapError reprStr)
    s := c.after
    if cmd.action matches .drop true .. then
      SQLean.Tests.assert (s.classes.isEmpty && s.members.map (·.oid) == [425] &&
        s.members.all (·.boundClass.isNone)) "DROP CLASS must preserve the loose extended hash function"
  SQLean.Tests.assert (s == initial) "DROP FAMILY removes the loose member"
  return 5
end SQLean.Tests
