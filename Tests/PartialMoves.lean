import SQLean.SchemaMoveContract.Partial

namespace SQLean.Tests.PartialMoves
open Advanced SchemaMoveContract SchemaMoveContract.Partial

private def row (cat : String) : Object :=
  ⟨cat,20000,some "app","f","owner","f",[],none,none,none,false,false,none,false,false⟩
private def ref (k : DroppedRoutineKind) (args : Option (List DataType)) : AlterObject :=
  ⟨.routine k ⟨some "app","f",args⟩,.setSchema "app"⟩

#guard routine? (ref .procedure (some [])) ==
  some (SchemaMove.mk (.catalog (.routine .procedure ["app","f"] (some []) none)) "app")
#guard routine? (ref .routine none) ==
  some (SchemaMove.mk (.catalog (.routine .routine ["app","f"] none none)) "app")
#guard routine? (ref .routine (some [default])) ==
  some (SchemaMove.mk (.catalog (.routine .routine ["app","f"] (some [⟨none,.unspecified,default⟩]) none)) "app")
#guard routine? (ref .procedure (some [default])) ==
  some (SchemaMove.mk (.catalog (.routine .procedure ["app","f"] (some [⟨none,.unspecified,default⟩]) none)) "app")
#guard (routine? (ref .function (some [default]))).isSome
#guard (routine? {ref .function none with action := .extensionDependency false "ext"}).isNone

#guard stationary (row "pg_proc") true
#guard stationary (row "pg_type") true
#guard !stationary (row "pg_type") false
#guard !stationary {row "pg_type" with implicitArray := true} true
#guard !stationary {row "pg_type" with relationRow := true} true
#guard !stationary (row "pg_extension") true

example (c : Checked source cmd) (s : State) (h : c.Agrees s) (bad : c.result = .refused first code)
    (locations dependencies : List Location) (extensions : List Extension) :
    ¬ Nonempty (Certificate (some {s with locations,dependencies,extensions}) cmd) :=
  c.excludes h bad

example (c : Checked source cmd) (h : c.Agrees s) (idle : c.result = .unchanged b o dst)
    (valid : legal s = true) (coherent : successor s (project s) = s) (loc : Located s o dst) :
    ∃ cert : Certificate (some s) cmd, cert.target = b ∧ cert.after.dependencies = s.dependencies ∧
        cert.after.locations = s.locations := by
  obtain ⟨cert,target,result,_⟩ := c.certificate h idle valid coherent loc
  exact ⟨cert,target,by rw [result]; rfl,by rw [result]; rfl⟩

end SQLean.Tests.PartialMoves
