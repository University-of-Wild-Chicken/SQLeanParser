import SQLean.PostgresGrammar.TypedModes.OwnerTypes

namespace SQLean.Tests.OwnerTypes
open PostgresGrammar.TypedModes.OwnerTypes ObjectOwnerContract

example (s : State) (p : Plan) (path : List String) (out : Outcome)
    (a : Resolution s p path out) (b : Resolution s p path (.rejected "42704")) :
    out = .rejected "42704" := a.unique b

example (s : State) (p : Plan) (path : List String)
    (a : Resolution s p path (.found row many)) (arr : wantsArray p = true) :
    row ∈ s.objects ∧ row.implicitArray = true := by
  obtain ⟨_,_,inside,implicit,_⟩ := a.array_link arr
  exact ⟨inside,implicit⟩

end SQLean.Tests.OwnerTypes
