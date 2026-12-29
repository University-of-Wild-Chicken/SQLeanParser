import SQLean.LanguageRoutineContract.Prerequisites

namespace SQLean.Tests.LanguageRoutinePrerequisites
open Advanced LanguageRoutineContract Prerequisites

private def routine (text : String) : String := Id.run do
  let .ok (.routineDeclaration r) := Advanced.parse text | return "other"
  return ((exclude? (.inl r)).map (·.code)).getD "conditional"

private def block (lang : Option String) (text : String) : Bool :=
  (exclude? (.inr (DoOption.body text :: lang.toList.map DoOption.language))).isSome

#guard routine "CREATE FUNCTION f() STRICT" == "language_routine.body"
#guard routine "CREATE FUNCTION f() LANGUAGE missing" == "language_routine.body"
#guard routine "CREATE FUNCTION f() SUPPORT missing" == "language_routine.body"
#guard routine "CREATE FUNCTION f() WINDOW STRICT" == "language_routine.body"
#guard block none "no_body"
#guard block (some "plpgsql") "no_body"
#guard !block (some "installed_alias") "no_body"
#guard !block (some "plpgsql") "BEGIN NULL; END"
#guard !block none "BEGIN END"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"languageRoutineState\":{}}"

end SQLean.Tests.LanguageRoutinePrerequisites
