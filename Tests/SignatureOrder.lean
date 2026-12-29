import SQLean.RenameContract.Spec

namespace SQLean.Tests.SignatureOrder
open RenameContract

private def proc : ObjectOwnerContract.Object :=
  {(default : ObjectOwnerContract.Object) with catalog := "pg_proc", name := "p", kind := "p", schema := some "app", oid := 16401, args := [23,1007]}
private def fn := {proc with kind := "f", oid := 16402, args := [23]}
private def agg := {proc with kind := "a", oid := 16403, args := []}
#guard possibleFull [23,23,1007,23] proc
#guard !possibleFull [1007,23] proc
#guard !possibleFull [23,1007] {proc with args := [23,23]}
#guard !possibleFull [23] agg
#guard independentFull .procedure (some proc) [proc]
#guard independentFull .procedure none [fn]
#guard !independentFull .routine none [fn]
#guard !independentFull .procedure (some proc) [fn,proc]
#guard match combineFull .procedure (some proc) [proc,fn] with
  | .error (.sql "42725") => true
  | _ => false
#guard match combineFull .procedure none [fn] with
  | .ok none => true
  | _ => false

end SQLean.Tests.SignatureOrder
