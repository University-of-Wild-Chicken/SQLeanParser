import SQLean.ConversionContract.RequirementJson

namespace SQLean.Tests.ConversionPrerequisites
open Advanced ConversionContract ConversionContract.Prerequisites

private def int : RoutineTargetType := .named ⟨⟨.int,[]⟩,false,false,[]⟩
private def array : RoutineTargetType := .named ⟨⟨.int,[]⟩,false,false,[none]⟩
private def sized : RoutineTargetType := .named ⟨⟨.int,[]⟩,true,true,[some 3]⟩
private def input : RoutineTargetArg := ⟨none,.input,int⟩
private def output : RoutineTargetArg := ⟨some "ignored",.output,int⟩
private def named : RoutineTarget := ⟨["f"],none,[]⟩
private def signature (args : List RoutineTargetArg) : RoutineTarget := {named with arguments := some args}

example : ¬ Nonempty (Certificate inventory (.createCast array sized .inout .implicit)) :=
  excludesCertificate (issue := .selfCast) rfl

example : ¬ Transition s (.createCast int array .binary .explicit) after :=
  excludes (issue := .arrayBinary) rfl

example : ¬ Transition s (.createCast int array (.function (signature [output])) .assignment) after :=
  excludes (issue := .castArity) rfl

example : ¬ Transition s (.createCast int int (.function (signature [input,output])) .explicit) after :=
  excludes (issue := .selfCast) rfl

example : ¬ Transition s (.createTransform false int "sql" (some (signature [])) none) after :=
  excludes (issue := .transformArity) rfl

example : ¬ Transition s (.createTransform true int "sql" (some named) (some named)) after :=
  excludes (issue := .sharedHandler) rfl

example : ¬ Transition s (.createTransform false int "sql" (some named) (some (signature [input]))) after :=
  excludes (issue := .sharedHandler) rfl

example : ¬ Transition s (.createTransform false int "sql" (some (signature [input]))
    (some (signature [input,output]))) after :=
  excludes (issue := .sharedHandler) rfl

example (r : Report source cmd) (bad : r.result = some issue) : ¬ Transition s cmd out :=
  r.excludes bad

-- The following cases need metadata. Bare routine names may resolve to
-- length coercions, and the output parameter contributes no input OID.
example : defect (.createCast int int (.function named) .explicit) = none := rfl
example : defect (.createCast int int (.function (signature [input,output,input])) .explicit) = none := rfl
example : defect (.createTransform false int "sql" (some (signature [input,output])) none) = none := rfl
example : defect (.dropCast false int array true) = none := rfl

private def prerequisite : CastRow :=
  ⟨2205,2206,"b","i",none,[],false,false,true,some 17000,some 1⟩

private def child : CastRow :=
  ⟨2205,1007,"f","e",some 17001,[⟨"pg_cast",17000⟩],false,false,false,none,none⟩

private def withRows (rows : List CastRow) : State :=
  ⟨true,["pg_catalog"],["pg_catalog"],[],[],[],[],[],rows,[],none⟩

example : cascadeCasts (withRows [prerequisite,child]) prerequisite = some (withRows []) := by decide
example : cascadeCasts (withRows [prerequisite]) prerequisite = none := by decide
example : referencesKnown (withRows [{prerequisite with dependentCount? := none},child]) child = false := by decide

end SQLean.Tests.ConversionPrerequisites
