import SQLean.CursorContract.ScanJson
import Tests.Support

namespace SQLean.Tests
open Advanced CursorContract

example (a : Scan.Action) (absent : named s n = []) :
    ¬ Nonempty (Certificate p tabs params (some s) (a.command n)) := by
  intro h
  obtain ⟨_,_,e,bound,_⟩ := (Scan.possible_iff a).mp h
  rw [absent] at bound
  contradiction

example (hits : named s n = [e]) (no : e.scrollable = some false)
    (back : e.scan move dir = .yes) :
    ¬ Nonempty (Certificate p tabs params (some s) (.fetch move dir n)) := by
  intro h
  obtain ⟨_,_,f,bound,⟨_,permission⟩,_⟩ := (Scan.possible_iff (.scan move dir)).mp h
  have same := (List.cons.inj (hits.symm.trans bound)).1
  subst f
  simp [back,no] at permission

example (h : Transition p tabs params s (.fetch false d n) after out)
    (bound : named s n = [e]) : out = e.output ∧ after = advanced s e false d := by
  obtain ⟨f,hf,_,rfl,rfl⟩ := (Scan.transition_iff (.scan false d)).mp h
  have same := (List.cons.inj (bound.symm.trans hf)).1
  subst f
  exact ⟨rfl,rfl⟩

def cursorScanTests : IO Unit := do
  let active : State := ⟨.active,false,[]⟩
  let sample := [CursorCommand.fetch false (.absolute 2) "a", .fetch true (.backward none) "a",
                 .fetch false (.relative 0) "a", .close (some "a")]
  for cmd in sample do
    let some plan := Scan.check? .basicV37 [] [] 1024 cmd | throw (IO.userError (reprStr cmd))
    SQLean.Tests.assert (plan.action.command plan.name == cmd) "exact cursor target and motion"
    SQLean.Tests.assert ((Scan.check .basicV37 [] [] none none cmd 1024).toOption.isSome) "open effect"
    SQLean.Tests.assert ((Scan.check .basicV37 [] [] (some active) none cmd 1024).toOption.isNone)
      "no fallback for a supplied registry"
    SQLean.Tests.assert ((Scan.check .basicV37 [] [] none (some ⟨true,false,[]⟩) cmd 1024).toOption.isNone)
      "no fallback for a portal projection"
  for cmd in [CursorCommand.close none, .close (some ""), .fetch false (.absolute 2147483648) "a"] do
    SQLean.Tests.assert ((Scan.check? .basicV37 [] [] 1024 cmd).isNone) "outside named cursor effects"

end SQLean.Tests
