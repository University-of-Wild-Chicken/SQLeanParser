import SQLean.PLpgSQL.DomainPlanning

namespace SQLean.Tests.PLpgSQLDomainPlanning
open Advanced PLpgSQL DomainChecks DomainRegions DomainPlanning

private def pos : Predicate := .compare .gt .value (.literal 0)
private def small : Predicate := .compare .le .value (.literal 2)
private def decrement := Operation.positive (some 1) (some (1,1))
private def interval := DomainLayers.Layer.mk (f := .integer) true [pos,small]

example : decideInt interval decrement none = some "23514" := by
  simp [decideInt,partition?,region?,decrement,interval,pos,small,literals] <;> rfl
example : decideInt ⟨true,[pos]⟩ decrement none = none := by
  simp [decideInt,partition?,region?,decrement,pos,literals] <;> rfl
example : decideInt interval (.positive (some 0) none) none = some "23514" := by
  simp [decideInt,partition?,region?,interval,pos,small,literals] <;> rfl
example : decideInt interval (.positive none none) none = some "23502" := by
  simp [decideInt,partition?,region?,interval,pos,small,literals] <;> rfl
example : decideInt ⟨false,[pos]⟩ decrement (some true) = some "00000" := by
  simp [decideInt,partition?,region?,decrement,pos,literals] <;> rfl
example : decideInt ⟨true,[pos]⟩ decrement (some true) = none := by
  simp [decideInt,partition?,region?,decrement,pos,literals] <;> rfl
example : decideInt ⟨false,[]⟩ decrement (some false) = none := by
  simp [decideInt,partition?,decrement] <;> rfl
example : decideInt ⟨false,[.constant (some false)]⟩ decrement none = none := by
  simp [decideInt,partition?,region?,decrement] <;> rfl
example : decideInt ⟨true,[.constant (some false)]⟩ .localWrite none = some "23502" := by
  simp [decideInt,partition?,region?] <;> rfl
example : decideInt ⟨false,[.compare .le .value (.literal hi)]⟩ .localWrite none = some "00000" := by
  simp [decideInt,partition?,region?,literals] <;> rfl
example : decideInt ⟨false,[.compare .lt .value (.literal hi)]⟩ .localWrite none = none := by
  simp [decideInt,partition?,region?,literals] <;> rfl
example : decideInt ⟨false,[.nullValue]⟩ .localWrite (some false) = some "23514" := by
  simp [decideInt,partition?,region?] <;> rfl
example : decideInt ⟨false,[.both pos small]⟩ decrement (some false) = some "23514" := by
  simp [decideInt,partition?,region?,decrement,pos,small,literals] <;> rfl
example : decideInt ⟨false,[.strict (.both pos small)]⟩ decrement none = none := by
  simp [decideInt,partition?,region?,decrement,pos,small,literals] <;> rfl
example : decideInt ⟨false,[.compare .le (.choose .least .value (.literal 1)) (.literal 1)]⟩
    .localWrite none = some "00000" := by
  simp [decideInt,partition?,region?,literals] <;> rfl

example : decideWrite .overwrite ⟨true,[]⟩ none = some "23502" := by decide
example : decideWrite .pair ⟨false,[.neg .nullValue]⟩ none = some "23514" := by decide
example : decideWrite .text ⟨true,[]⟩ (some [false]) = some "00000" := by decide
example : decideWrite .text ⟨true,[]⟩ none = none := by decide
example : decideEquality ⟨true,[]⟩ (some [true,false]) = none := by decide

example (c : DomainPlanning.Certificate p doc) : c.input.Sound c.sqlstate := c.sound

end SQLean.Tests.PLpgSQLDomainPlanning
