import SQLean.PLpgSQL.PolymorphicReturn

namespace SQLean.Tests.PLPolymorphicReturn
open SQLean.Advanced SQLean.RoutineContract SQLean.PLpgSQL.PolymorphicReturn
open SQLean.RoutineContract.OutputShape (Shape)

private def witness? (sql : String) : Option ((r : Routine) × Witness r) := do
  let .ok (.routine r) := SQLean.Advanced.parse ("CREATE FUNCTION f" ++ sql ++ " LANGUAGE plpgsql") | none
  return ⟨r,← certify r⟩

private def array := "(x anyarray) RETURNS anyarray AS $$ BEGIN RETURN x; END $$"
private def strict := "(x anyelement) RETURNS boolean STRICT AS $$ BEGIN RETURN true; END $$"
private def pick := "(x anyarray) RETURNS anyelement AS $$ BEGIN RETURN x[1]; END $$"
private def accepted (sql : String) : Bool := (witness? sql).isSome

#guard accepted array
#guard accepted strict
#guard accepted pick
#guard accepted "(anycompatible,anycompatible) RETURNS anycompatible AS $$ BEGIN RETURN $2; END $$"
#guard accepted "(x anycompatiblerange, y anycompatiblearray) RETURNS anycompatiblerange AS $$ BEGIN RETURN x; END $$"
#guard !accepted "(x anyarray) RETURNS anyelement AS $$ BEGIN RETURN x; END $$"
#guard !accepted "(x anyarray) RETURNS anyelement AS $$ BEGIN RETURN x[1][2]; END $$"
#guard !accepted "(x anyelement) RETURNS anyelement AS $$ BEGIN RETURN x + 1; END $$"
#guard !accepted "(x anyarray) RETURNS anyarray AS $$ BEGIN RETURN missing; END $$"
#guard !accepted "(x anyarray, y anycompatiblearray) RETURNS anyarray AS $$ BEGIN RETURN y; END $$"
#guard !accepted "(x anyelement) RETURNS boolean AS $$ BEGIN RAISE NOTICE '%', x; RETURN false; END $$"

private def a : ArrayValue Int := ⟨[(-1,3)],[some 7,none,some 5],by decide,by decide⟩
private def b : ArrayValue Int := ⟨[(1,2),(1,1)],[some 3,some 4],by decide,by decide⟩
#guard a.get (-1) == some 7
#guard a.get 0 == none
#guard a.get 1 == some 5
#guard a.get 2 == none
#guard b.get 1 == none

private abbrev family (_ : Shape) := Int

private def nulls (r : Routine) : Frame r family where
  read := fun _ => none
  flags := List.replicate (inputArgs r).length true
  width := by simp
  actual := by
    intro s slot
    have bound : slot.index < (inputArgs r).length := by
      apply Nat.lt_of_not_ge
      intro h
      have eq := slot.typed
      simp [ContainerBody.slotShape,List.getElem?_eq_none (by omega : (inputArgs r).length ≤ slot.index)] at eq
    simp [List.getElem?_eq_getElem (by simpa using bound :
      slot.index < (List.replicate (inputArgs r).length true).length)]

private def action (sql : String) : String := Id.run do
  let some ⟨r,w⟩ := witness? sql | return "open"
  match w.run (nulls r) with
  | none => return "unresolved"
  | some .bypass => return "bypass"
  | some (.returned none) => return "null"
  | some (.returned (some _)) => return "value"

#guard action strict == "bypass"
#guard action array == "null"
#guard action pick == "null"
#guard action "(anyelement) RETURNS boolean AS $$ BEGIN RETURN false; END $$" == "value"

end SQLean.Tests.PLPolymorphicReturn
