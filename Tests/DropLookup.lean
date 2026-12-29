import SQLean.ObjectDropContract.Lookup
namespace SQLean.Tests.DropLookup
open ObjectDropContract

#guard protectedType ⟨"pg_type",23,0⟩
#guard protectedType ⟨"pg_type",11999,0⟩
#guard !protectedType ⟨"pg_type",12000,0⟩
#guard !protectedType ⟨"pg_class",23,0⟩

example (s : State) (cmd : Advanced.ObjectRemoval) (es : List RoutineDropContract.Dependency)
    (roots : List RoutineDropContract.Address) :
    nameSlice {s with graph := {s.graph with dependencies := es, pinned := roots}} cmd =
      nameSlice s cmd := rfl

example (c : Lookup.Checked source cmd) (ok : c.result = .skipped targets) :
    Nonempty (Certificate (some c.facts) cmd) :=
  c.certificate rfl ok c.consistent

example (c : RoutineDropContract.Lookup.Checked source cmd)
    (ok : c.result = .skipped targets) :
    Nonempty (RoutineDropContract.Certificate c.facts.graph cmd) :=
  c.certificate rfl ok c.consistent

example (s : RoutineDropContract.State) (cmd : Advanced.RoutineRemoval)
    (independent : RoutineDropContract.needsColumns cmd = false)
    (cols : List RoutineDropContract.Column) (es : List RoutineDropContract.Dependency) :
    RoutineDropContract.nameSlice {s with columns := cols, dependencies := es} cmd =
      RoutineDropContract.nameSlice s cmd := by
  simp [RoutineDropContract.nameSlice, independent]

end SQLean.Tests.DropLookup
