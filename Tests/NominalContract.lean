import SQLean.NominalContract.Checker
import SQLean.DDLContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced NominalContract

private def stateType : EnumType := ⟨⟨"work", "task_state"⟩, ["ready", "done"]⟩
private def snapshot : Snapshot := ⟨["work","pg_catalog"], [stateType], [⟨"work","seq"⟩], [], [], none, none⟩

example : InputValid snapshot [] ⟨.enumeration stateType, false⟩ (.literal (.text "ready")) false :=
  .atom (.literal (by decide))

def nominalContractTests : IO Nat := do
  let decl ← expectOk "nominal DDL syntax" (Advanced.parse "CREATE TABLE t (id UNKNOWN)")
  let .createTable table := decl | throw (IO.userError "missing parsed table declaration")
  SQLean.Tests.assert (table.columns.map (·.type.name) == [.named none "unknown"]) "lost the type reference"
  match DDLContract.check .basicV37 [] [] decl with
  | .error (.unsupported _) => pure ()
  | _ => throw (IO.userError "unresolved column type must be unsupported")
  for (source,expected) in [
      ("SELECT 'ready'::task_state", true), ("SELECT NULL::work.task_state[]", true),
      ("SELECT ARRAY['ready', NULL]::work.task_state[]", true), ("SELECT 'seq'::regclass", true),
      ("SELECT 'typo'::task_state", false), ("SELECT NULL::missing.task_state", false),
      ("SELECT '/* TEMPLATE: schema */seq'::regclass", false)] do
    let .query q ← expectOk source (Advanced.parse source) | throw (IO.userError "expected query")
    let actual := NominalContract.check snapshot [] q
    SQLean.Tests.assert (actual.isOk == expected) source
    let rebuilt ← expectOk "nominal canonical" (Advanced.parse (Advanced.renderPostgres (.query q)))
    SQLean.Tests.assert (rebuilt == .query q) "nominal type identity changed in canonical SQL"
  pure 8

end SQLean.Tests
