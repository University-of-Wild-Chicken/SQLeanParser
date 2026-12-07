import SQLean.SystemViewContract.Checker
import SQLean.SystemViewContract.Json
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced SystemViewContract

example : Domain.yesNo.base = .varchar [3] := rfl
example : View.columns.fields.length = 44 := rfl

def systemViewTests : IO Nat := do
  let readQuery := fun sql => do
    let .query q ← expectOk sql (Advanced.parse sql) | throw (IO.userError "expected SELECT")
    return q
  let q ← readQuery "SELECT table_name AS item, is_typed, table_name::text AS display FROM information_schema.tables WHERE table_schema='public'"
  let c ← expectOk "system-domain descriptor" ((SystemViewContract.check .basicV37 .pg16 [] q).mapError reprStr)
  SQLean.Tests.assert (c.domains == [some .identifier,some .yesNo,none]) "SQL domains were discarded"
  SQLean.Tests.assert (c.output.map (·.type.base) == [.name,.varchar [3],.text]) "incorrect protocol types"
  let allFields ← readQuery "SELECT c.* FROM information_schema.columns c"
  let all ← expectOk "all 44 ordered view attributes" ((SystemViewContract.check .basicV37 .pg16 [] allFields).mapError reprStr)
  SQLean.Tests.assert (all.output.map (·.name) == View.columns.fields.map Prod.fst &&
    all.domains == View.columns.fields.map (some ∘ Prod.snd)) "incomplete system view"
  let existsQuery ← readQuery "SELECT EXISTS (SELECT column_name FROM information_schema.columns WHERE table_schema=CURRENT_SCHEMA)"
  let ex ← expectOk "system view EXISTS" ((SystemViewContract.check .basicV37 .pg16 [] existsQuery).mapError reprStr)
  SQLean.Tests.assert (ex.domains == [none] && ex.output == [⟨"exists",⟨.bool,false⟩,none⟩]) "wrong EXISTS descriptor"
  expectError "unknown system domain coercion" (SystemViewContract.check .basicV37 .pg16 []
    (← readQuery "SELECT ordinal_position+1 FROM information_schema.columns"))
  expectError "missing catalog" (SystemViewContract.decode "{}")
  expectError "incomplete catalog" (SystemViewContract.decode "{\"informationSchema\":{}}")
  expectError "zero budget" (SystemViewContract.check .basicV37 .pg16 [] q 0)
  return 7

end SQLean.Tests
