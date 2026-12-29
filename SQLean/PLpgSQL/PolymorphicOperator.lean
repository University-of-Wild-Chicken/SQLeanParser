import SQLean.PLpgSQL.PolymorphicEntry
import SQLean.RoutineContract.Checker

namespace SQLean.PLpgSQL.PolymorphicOperator
open Advanced SelectContract RoutineContract PolymorphicEntry

/-- The selected body is a direct return of an argument plus an int4
offset, or an array starting with that operation. Resolution of the call
and its result OID must succeed before we can refute this operator. -/
structure MissingOffset (r : Routine) (t : ScalarType) where
  entry : PolymorphicEntry.Witness r
  selected : Selected r entry.program
  shape : entry.body = .selected selected
  expression : (selected.operation matches .plus _ | .pair ..) = true
  notStrict : entry.behavior.strict = false
  one : (inputArgs r).length = 1
  function : (r.result != .procedure) = true
  concrete : Routine
  bound : invocationRoutine r (some [t]) false = .ok concrete
  missing : FirstFailure.refusal? .addition (.known ⟨t,true⟩) (.known ⟨.int32,false⟩) = some .addition

/-- No value of the argument, even SQL NULL, can skip this operation. -/
theorem MissingOffset.enters (w : MissingOffset r t) (isNull : Bool) :
    nullInputAction? r [isNull] = some .enterBody :=
  w.entry.enter [isNull] w.function w.one.symm (by simp [w.notStrict])

def refute? (r : Routine) (t : ScalarType) : Option (MissingOffset r t) := do
  let w ← PolymorphicEntry.certify r
  match shape : w.body with
  | .straight _ => none
  | .selected selected =>
    if expression : selected.operation matches .plus _ | .pair .. then
      if ns : w.behavior.strict = false then
        if one : (inputArgs r).length = 1 then
          if fn : r.result != .procedure then
            match bound : invocationRoutine r (some [t]) false with
            | .ok concrete =>
              match missing : FirstFailure.refusal? .addition (.known ⟨t,true⟩)
                  (.known ⟨.int32,false⟩) with
              | some .addition => return ⟨w,selected,shape,expression,ns,one,fn,concrete,bound,missing⟩
              | _ => none
            | .error _ => none
    none

end SQLean.PLpgSQL.PolymorphicOperator
