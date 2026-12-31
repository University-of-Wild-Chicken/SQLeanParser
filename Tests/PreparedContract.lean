import SQLean.PreparedContract.Report
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced SelectContract PreparedContract

/-- Registry elaboration leaves the complete body and name intact. -/
example (h : Elaboration catalog (.prepare d) resolved) :
    ∃ d', resolved = .prepare d' ∧ d'.name = d.name ∧ d'.body = d.body ∧
      (d'.types = d.types ∨ (∃ t, inferNext? d = some t ∧ d'.types = d.types ++ [t]) ∨
        ∃ signature : ColumnInputs.Signature catalog d, d'.types = signature.types) := by
  cases h with
  | written => exact ⟨_,rfl,rfl,rfl,.inl rfl⟩
  | inferred position => exact ⟨_,rfl,rfl,rfl,.inr (.inl ⟨_,position,rfl⟩)⟩
  | columns signature => exact ⟨_,rfl,rfl,rfl,.inr (.inr ⟨signature,rfl⟩)⟩

/-- Every repeated use of an inferred slot has the same concrete input. -/
example (signature : ColumnInputs.Signature catalog d)
    (left : (i,a) ∈ signature.uses) (right : (i,b) ∈ signature.uses) : a = b := by
  have l := ((signature.binding_iff i a).mp left).2
  have r := ((signature.binding_iff i b).mp right).2
  exact Option.some.inj (l.symm.trans r)

private def inferredColumns (sql : String) : Option (List DataType) := do
  let .prepared (.prepare d) ← (Advanced.parse sql).toOption | none
  let catalog : Catalog := [{name := "items", columns := [
    {name := "id",type := ⟨.int,[]⟩}, {name := "tag",type := ⟨.varchar,[8]⟩}]}]
  return (← ColumnInputs.infer? catalog d).types

#guard inferredColumns "PREPARE p AS SELECT * FROM items WHERE id=$2 AND tag=$1" ==
  some [⟨.text,[]⟩,⟨.int,[]⟩]
#guard inferredColumns "PREPARE p AS UPDATE items SET tag=$2 WHERE tag=$1" ==
  some [⟨.text,[]⟩,⟨.varchar,[]⟩]
#guard inferredColumns "PREPARE p AS SELECT * FROM items WHERE id=$2" == none
#guard inferredColumns "PREPARE p AS SELECT * FROM items WHERE id=$1 AND tag=$1" == none
#guard inferredColumns "PREPARE p(int) AS SELECT * FROM items WHERE id=$1" == none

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

namespace SQLean.Tests
open Advanced SelectContract PreparedContract

/-- Empty-catalog consumers still recover the ordinary SELECT derivation. -/
example (step : Transition p [] reg (.prepare d) output after) (form : d.body = .query q) :
    ∃ out, after = ⟨d,out⟩ :: reg ∧ SelectValid p [] (parameters d) q out := by
  cases step with
  | prepare _ valid => exact ⟨_,rfl,DefinitionValid.selectValid valid form⟩

/-- An installed aggregate retains both its exact query and a parameter
trace with positive numbered slots, including nested ON predicates. -/
example (h : AggregateDefinitionValid p catalog d out) (form : d.body = .query q) :
    ∃ uses, AggregateBody p catalog (parameters d) q out uses ∧
      numbered uses = true ∧ ParameterOrder uses := by
  obtain ⟨_,uses,body,proof,slots⟩ := h.body
  cases form.symm.trans body
  exact ⟨uses,proof,slots,numbered_order slots⟩

example : numbered [.numbered 2,.numbered 1,.numbered 2] = true := by decide
example : numbered [.numbered 1,.anonymous 2] = false := by decide
example : numbered [.numbered 0] = false := by decide
example : existsJoin .full left right test items = false := rfl

end SQLean.Tests
