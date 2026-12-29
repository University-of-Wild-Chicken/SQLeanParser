import SQLean.RoutineContract.SQLDeclarationExclusions

namespace SQLean.Tests.SQLDeclarationExclusions
open Advanced RoutineContract.SQLDeclarationExclusions

private def reason (source : String) : Option Rule := do
  let .ok (.routineDeclaration d) := Advanced.parse source | none
  return (← exclude? d).rule

private def fn := "CREATE FUNCTION f(x int) RETURNS int "
private def proc := "CREATE PROCEDURE p() "
private def quoted := "LANGUAGE SQL AS 'SELECT 1' "

#guard reason (fn ++ quoted ++ "RETURN x") == some .conflictingBodies
#guard reason (fn ++ "AS 'SELECT x' RETURN x") == some .conflictingBodies
#guard reason (fn ++ quoted ++ "BEGIN ATOMIC SELECT x; END") == some .conflictingBodies
#guard reason (proc ++ quoted ++ "BEGIN ATOMIC SELECT 2; END") == some .conflictingBodies
#guard reason (proc ++ "LANGUAGE SQL WINDOW AS 'INSERT INTO missing VALUES (1)'") ==
  some .procedureOption
#guard reason (proc ++ quoted ++ "WINDOW RETURN 1") == some .procedureOption
#guard reason (proc ++ "LANGUAGE SQL LANGUAGE SQL WINDOW AS 'SELECT 1'") ==
  some .duplicateOption
#guard reason (proc ++ "WINDOW LANGUAGE SQL LANGUAGE SQL AS 'SELECT 1'") ==
  some .procedureOption
#guard reason (fn ++ quoted ++ "AS 'SELECT 2'") == some .duplicateOption
#guard reason (fn ++ "WINDOW WINDOW " ++ quoted) == some .duplicateOption
#guard reason (fn ++ "LANGUAGE SQL AS 'a', 'b'") == none
#guard reason (fn ++ "LANGUAGE SQL WINDOW AS 'SELECT x'") == none
#guard reason (fn ++ quoted) == none
#guard reason (fn ++ "LANGUAGE SQL RETURN x") == none
#guard reason (fn ++ "LANGUAGE SQL BEGIN ATOMIC SELECT x; END") == none
#guard reason (proc ++ "LANGUAGE SQL SECURITY INVOKER AS 'SELECT 1'") == none
#guard reason (fn ++ "LANGUAGE c AS 'a','b'") == none

example {d : RoutineDeclaration} (a b : Exclusion d) : a.rule = b.rule :=
  a.refused.unique b.refused

example {d : RoutineDeclaration} (e : Exclusion d) (s : LanguageRoutineContract.State) :
    ¬ Nonempty (LanguageRoutineContract.Registered (some s) d (fun _ => True)) :=
  e.refused.noRegistration (some s) (fun _ => True)

end SQLean.Tests.SQLDeclarationExclusions
