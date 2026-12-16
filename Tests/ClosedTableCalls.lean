import SQLean.SelectContract.Spec

namespace SQLean.SelectContract

private def oneFunction (input output : ScalarType) : EffectiveTableFunction :=
  ⟨"public","x",true,[input.dataType],.scalar output.dataType none⟩

private def testCall (entries : List EffectiveTableFunction) (arg : ScalarInput) (s : Option String) :
    Except FunctionTableError EffectiveTableFunction :=
  (closedTableCall {tableFunctions := entries, closedTableFunctions := [["x"]]} ["x"] [arg] [s] [.none]).map Subtype.val

set_option maxRecDepth 4000
example : (testCall [oneFunction .int32 .int64] (.known ⟨.smallInt,false⟩) none).toOption =
    some (oneFunction .int32 .int64) := by decide
example : (testCall [oneFunction .int32 .int64, oneFunction .text .int32] (.unknown false)
    (some "wrong")).toOption = some (oneFunction .text .int32) := by decide
example : (testCall [oneFunction .int32 .int64] (.known ⟨.bool,false⟩) none).toOption = none := by decide
example : (testCall [oneFunction .int32 .int64, oneFunction .int64 .text] (.unknown true) none).toOption = none := by decide
example : (testCall [oneFunction .int64 .int32, oneFunction .doublePrecision .text]
    (.known ⟨.int32,false⟩) none).toOption = some (oneFunction .doublePrecision .text) := by decide
example : (testCall [oneFunction .int32 .int64, oneFunction .int32 .text]
    (.known ⟨.int32,false⟩) none).toOption = none := by decide

end SQLean.SelectContract
