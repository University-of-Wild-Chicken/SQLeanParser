import SQLean.SelectContract.ExpressionSpec

namespace SQLean.Tests

open Advanced SelectContract

example : ExprValid [] Scope.empty (.pgScalar (.booleanTest none false) [.null])
    (some ⟨.bool, false⟩) [] :=
  .pgScalar (selected := ⟨[.bool], ⟨.bool, false⟩⟩) (.cons .null .nil) rfl

example : ExprValid [] Scope.empty (.pgScalar .complement [.literal (.int 3)])
    (some ⟨.int32, false⟩) [] :=
  .pgScalar (selected := ⟨[.int32], ⟨.int32, false⟩⟩) (.cons (.int (by decide)) .nil) rfl

example : PgFormRefuted NoSubqueries [] [] Scope.empty (.booleanTest (some true) false)
    [.literal (.int 1)] "42804" :=
  ⟨⟨[some ⟨.int32, false⟩], [], .nonBoolean, .cons (.int (by decide)) .nil, rfl, rfl⟩⟩

example : PgFormRefuted NoSubqueries [] [] Scope.empty .atTimeZone
    [.literal (.int 42), .literal (.text "UTC")] "42883" :=
  ⟨⟨[some ⟨.int32, false⟩, some ⟨.text, false⟩], [], .undefined,
    .cons (.int (by decide)) (.cons .text .nil), rfl, rfl⟩⟩

example : ExprValid [] Scope.empty (.pgScalar (.jsonTest .object (.explicit true false) false)
    [.literal (.text "{}")]) (some ⟨.bool, false⟩) [] :=
  .pgScalar (selected := ⟨[.text], ⟨.bool, false⟩⟩) (.cons .text .nil) rfl

example : ExprValid [] Scope.empty (.pgScalar (.normalized (some .nfd) true) [.null])
    (some ⟨.bool, true⟩) [] :=
  .pgScalar (selected := ⟨[.text], ⟨.bool, true⟩⟩) (.cons .null .nil) rfl

example : PgFormRefuted NoSubqueries [] [] Scope.empty (.document true)
    [.literal (.int 1)] "42804" :=
  ⟨⟨[some ⟨.int32, false⟩], [], .wrongType, .cons (.int (by decide)) .nil, rfl, rfl⟩⟩

example : ExprValid [] Scope.empty (.pgScalar (.xml (.concat 1)) [.null])
    (some ⟨.catalogAtom .xml, true⟩) [] :=
  .pgScalar (selected := ⟨[.catalogAtom .xml], ⟨.catalogAtom .xml, true⟩⟩) (.cons .null .nil) rfl

example : PgFormRefuted NoSubqueries [] [] Scope.empty (.xml (.serialize true ⟨.int, []⟩ none))
    [.null] "42846" :=
  ⟨⟨[none], [], .cannotCast, .cons .null .nil, rfl, rfl⟩⟩

example : ExprValid [] Scope.empty (.pgScalar (.jsonConstruct (.object [] none .omitted none)) [])
    (some ⟨.json, false⟩) [] :=
  .pgScalar (selected := ⟨[], ⟨.json, false⟩⟩) .nil rfl

example : PgFormRefuted NoSubqueries [] [] Scope.empty
    (.jsonConstruct (.array [.json none] none none)) [.literal (.int 1)] "42804" :=
  ⟨⟨[some ⟨.int32, false⟩], [], .wrongType, .cons (.int (by decide)) .nil, rfl, rfl⟩⟩

end SQLean.Tests
