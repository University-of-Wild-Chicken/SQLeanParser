import SQLean.SchemaMoveContract.Relocation
namespace SQLean.Tests.RoutineLookup
open Advanced RenameContract

/-- Any later registration of the missing all-argument identities
preserves the rejection, including its SQLSTATE. -/
example (s : State) (k : LabelRoutineKind) (ns : List Name)
    (ds os : Option (List RoutineTargetArg))
    (bad : resolveWrittenRoutine {s with signatures := []} k ns ds os = .error (.sql code)) :
    resolveWrittenRoutine s k ns ds os = .error (.sql code) :=
  ((written_refine s k ns ds os).settled (by rw [bad]; simp)).trans bad

example (s : State) (k : LabelRoutineKind) (ns : List Name)
    (ds os : Option (List RenameArgument))
    (ok : resolveRoutine {s with signatures := []} k ns ds os = .ok row) :
    resolveRoutine s k ns ds os = .ok row :=
  ((routine_refine s k ns ds os).settled (by rw [ok]; simp)).trans ok

private def pro (id : Nat) (args : List Nat) : ObjectOwnerContract.Object :=
  ⟨"pg_proc",id,some "app","p","owner","p",args,none,none,none,false,false,none,false,false⟩

private def catalog : State :=
  {(default : State) with owners :=
    {(default : ObjectOwnerContract.State) with
      searchPath := ["app"], usableSchemas := ["app"],
      objects := [pro 17401 [23],pro 17402 []], closedNames? := some [("pg_proc","p"),("pg_proc","absent")]}}

#guard match resolveRoutineOids catalog .procedure ["p"] [23] true false with
  | .ok o => o.oid == 17401
  | _ => false
#guard match resolveRoutineOids catalog .procedure ["absent"] [23] true true with
  | .error (.sql "42883") => true
  | _ => false
#guard match resolveRoutineOids catalog .procedure ["p"] [23] true true with
  | .error .outside => true
  | _ => false
#guard match resolveRoutineOids {catalog with signatures := [⟨17401,[23]⟩,⟨17402,[23]⟩]}
    .procedure ["p"] [23] true true with
  | .error (.sql "42725") => true
  | _ => false

end SQLean.Tests.RoutineLookup
