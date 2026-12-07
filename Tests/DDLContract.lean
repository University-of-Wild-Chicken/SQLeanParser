import SQLean.DDLContract.Checker
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract DDLContract

private def keyed : CatalogTable := {
  name := "original"
  schema := some "app"
  exposeUnqualified := true
  columns := [
    {name := "k", type := ⟨.int, []⟩, nullable := some false},
    {name := "v", type := ⟨.text, []⟩, defaultValue := some (.literal (.text "base"))}]
  primaryKey := ["k"]
  uniqueKeys := [["v", "k"]]
  namedKeys := [("key_index", ["k"]), ("pair_index", ["v", "k"])]
  columnCollations := [("v", .c)]
}

private def renamed : CatalogTable := {keyed with
  columns := [keyed.columns[0]!, {keyed.columns[1]! with name := "value"}]
  uniqueKeys := [["value", "k"]]
  namedKeys := [("key_index", ["k"]), ("pair_index", ["value", "k"])]
  columnCollations := [("value", .c)]}

private def renameStatement : Advanced.Statement := .alterTable "original" [.renameColumn "v" "value"]

/-- Derive the exact new table and its preserved defaults, keys and collation
associations directly from the rename rule. -/
example : Transition [keyed] renameStatement [renamed] :=
  .renameColumn (table := keyed) rfl (by decide) (by decide) (by decide)

def ddlContractTests : IO Nat := do
  let extra := {keyed with name := "other", primaryKey := [], uniqueKeys := [], namedKeys := []}
  let changed ← expectOk "rename column transition"
    ((DDLContract.check .basicV36 [keyed, extra] [] renameStatement).mapError reprStr)
  have _step : Transition [keyed, extra] renameStatement changed.outputCatalog := changed.transition
  SQLean.Tests.assert (changed.outputCatalog == [renamed, extra]) "column rename lost catalog metadata"
  let tableRename : Advanced.Statement := .alterTable "original" [.renameTable "destination"]
  let changed ← expectOk "rename table transition"
    ((DDLContract.check .basicV36 [keyed, extra] [] tableRename).mapError reprStr)
  SQLean.Tests.assert (changed.outputCatalog == [{keyed with name := "destination"}, extra])
    "table rename changed metadata or another table"
  let shadow := {keyed with schema := some "back", exposeUnqualified := false}
  match DDLContract.check .basicV36 [keyed, shadow] [] (.dropTable "original") with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "unmodeled visibility change received a DROP certificate")
  let hidden ← expectOk "DROP IF EXISTS ignores invisible tables"
    ((DDLContract.check .basicV36 [shadow] [] (.dropTable "original" true)).mapError reprStr)
  SQLean.Tests.assert (hidden.outputCatalog == [shadow]) "dropped hidden table"
  let collision : Advanced.Statement := .alterTable "original" [.renameTable "pair_index"]
  match DDLContract.check .basicV36 [keyed] [] collision with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "existing index acquired a new table identity")
  let indexName := {extra with name := "front"}
  let back := {keyed with name := "old", schema := some "back", primaryKey := [], uniqueKeys := [], namedKeys := []}
  let front := {indexName with namedKeys := [("fresh", ["k"])]}
  match DDLContract.check .basicV36 [front, back] [] (.alterTable "old" [.renameTable "fresh"]) with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "index in a different schema could hide the renamed table")
  let masked := {back with name := "pair_index", exposeUnqualified := false}
  match DDLContract.check .basicV36 [keyed, masked] [] (.alterTable "original" [.dropColumn "v"]) with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "removing an index could expose a hidden table")
  let unregistered := {keyed with namedKeys := []}
  match DDLContract.check .basicV36 [unregistered] [] (.dropTable "absent" true) with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "conditional DROP assumed unknown index names were free")
  let composite := {keyed with primaryKey := ["k", "v"], namedKeys := [("pk", ["k", "v"])]}
  let dropped ← expectOk "DROP part of a primary key"
    ((DDLContract.check .basicV36 [composite] [] (.alterTable "original" [.dropColumn "k"])).mapError reprStr)
  let some output := dropped.outputCatalog.head? | throw (IO.userError "missing successor table")
  SQLean.Tests.assert (output.primaryKey.isEmpty && output.uniqueKeys.isEmpty && output.namedKeys.isEmpty &&
    output.columnCollations == [("v", .c)] && output.columns.map (·.nullable) == [some false])
    "dropping part of a composite key lost residual NOT NULL or local metadata"
  pure 9

end SQLean.Tests
