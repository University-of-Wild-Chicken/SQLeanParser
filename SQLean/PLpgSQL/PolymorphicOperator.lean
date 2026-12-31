import SQLean.PLpgSQL.PolymorphicEntry
import SQLean.RoutineContract.Checker

namespace SQLean.PLpgSQL.PolymorphicOperator
open Advanced SelectContract RoutineContract PolymorphicEntry

/-- The selected body is a direct return of an argument plus an int4
offset, or an array starting with that operation. Resolution of the call
and its result OID must succeed before we can refute this operator. -/
structure OffsetRefusal (r : Routine) (t : ScalarType) where
  entry : PolymorphicEntry.Witness r
  selected : Selected r entry.program
  shape : entry.body = .selected selected
  expression : (selected.operation matches .plus _ | .pair ..) = true
  one : (inputArgs r).length = 1
  function : (r.result != .procedure) = true
  concrete : Routine
  bound : invocationRoutine r (some [t]) false = .ok concrete
  missing : FirstFailure.refusal? .addition (.known ⟨t,true⟩) (.known ⟨.int32,false⟩) = some .addition

/-- A caller supplying only the type vector can refute the invocation
only if the body must run even on a NULL argument. A caller with actual
arguments instead checks its own entry action before using OffsetRefusal. -/
structure MissingOffset (r : Routine) (t : ScalarType) extends OffsetRefusal r t where
  notStrict : entry.behavior.strict = false

/-- No value of the argument, even SQL NULL, can skip this operation. -/
theorem MissingOffset.enters (w : MissingOffset r t) (isNull : Bool) :
    nullInputAction? r [isNull] = some .enterBody :=
  w.entry.enter [isNull] w.function w.one.symm (by simp [w.notStrict])

def offset? (r : Routine) (t : ScalarType) : Option (OffsetRefusal r t) := do
  let w ← PolymorphicEntry.certify r
  match shape : w.body with
  | .straight _ => none
  | .selected selected =>
    if expression : selected.operation matches .plus _ | .pair .. then
      if one : (inputArgs r).length = 1 then
        if fn : r.result != .procedure then
          match bound : invocationRoutine r (some [t]) false with
          | .ok concrete =>
            match missing : FirstFailure.refusal? .addition (.known ⟨t,true⟩)
                (.known ⟨.int32,false⟩) with
            | some .addition => return ⟨w,selected,shape,expression,one,fn,concrete,bound,missing⟩
            | _ => none
          | .error _ => none
    none

def refute? (r : Routine) (t : ScalarType) : Option (MissingOffset r t) := do
  let w ← offset? r t
  if ns : w.entry.behavior.strict = false then return ⟨w,ns⟩
  none

end SQLean.PLpgSQL.PolymorphicOperator
