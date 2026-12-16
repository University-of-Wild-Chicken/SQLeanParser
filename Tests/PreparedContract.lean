import SQLean.PreparedContract.Report
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract PreparedContract

/-- Registry elaboration leaves the complete body and name intact. -/
example (h : Elaboration (.prepare d) resolved) :
    ∃ d', resolved = .prepare d' ∧ d'.name = d.name ∧ d'.body = d.body ∧
      (d'.types = d.types ∨ ∃ t, inferNext? d = some t ∧ d'.types = d.types ++ [t]) := by
  cases h with
  | written => exact ⟨_,rfl,rfl,rfl,.inl rfl⟩
  | inferred position => exact ⟨_,rfl,rfl,rfl,.inr ⟨_,position,rfl⟩⟩

example : assignment (.decimal "1.4") (some ⟨.numeric [],false⟩) .int32 = .accepted := by decide
example : assignment (.literal (.bool true)) (some ⟨.bool,false⟩) .text = .accepted := by decide
example : assignment (.literal (.bool true)) (some ⟨.bool,false⟩) .int32 = .refused "42804" := by decide

/-- An execution preserves the entire registry and returns its bound descriptor. -/
example (step : Transition profile catalog reg (.execute name args) output after) :
    after = reg ∧ ∃ e, named reg name = [e] ∧ output = e.output := by
  cases step with
  | execute bound _ => exact ⟨rfl, _, bound, rfl⟩

example (step : Transition profile catalog reg (.deallocate none) output after) :
    output = [] ∧ after = [] := by cases step; exact ⟨rfl, rfl⟩

def preparedContractTests : IO Nat := do
  let .prepared cmd ← expectOk "PREPARE parser" ((Advanced.parse "PREPARE p(int) AS SELECT $1 AS n").mapError toString)
    | throw (IO.userError "unexpected PREPARE AST")
  let created ← expectOk "certify PREPARE"
    ((PreparedContract.check .basicV37 [] [] cmd).mapError reprStr)
  SQLean.Tests.assert (created.output.isEmpty && created.after.length == 1) "wrong preparation transition"
  let result ← expectOk "certify EXECUTE"
    ((PreparedContract.check .basicV37 [] created.after (.execute "p" [.null])).mapError reprStr)
  SQLean.Tests.assert (result.output.map (·.name) == ["n"] && result.after == created.after)
    "EXECUTE lost its prepared descriptor or changed registry"
  let removed ← expectOk "certify DEALLOCATE PREPARE"
    ((PreparedContract.check .basicV37 [] result.after (.deallocate (some "p"))).mapError reprStr)
  SQLean.Tests.assert (removed.after.isEmpty && removed.output.isEmpty) "DEALLOCATE left a live binding"
  pure 3

end SQLean.Tests
