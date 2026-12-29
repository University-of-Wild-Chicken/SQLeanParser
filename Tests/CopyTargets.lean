import SQLean.CopyContract.TargetLookup

namespace SQLean.Tests.CopyTargets
open Advanced CopyContract CopyContract.Required

example {id : ConstraintRef} (w : Transfer p ts s opts (.relation id ns) input pred cols) :
    ∃ t ∈ ts, t.matchesReference id.name id.schema = true :=
  Required.relation ⟨_,_,_,_,_,_,w⟩

example (w : Transfer p ts s opts (.statement (.update u)) input pred cols) :
    Binds u.table u.schema ts :=
  writes (body := .update u) ⟨_,_,_,_,_,_,w⟩

example (w : Read ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ ts) :
    Read r ts := (Required.set w).2

example (w : TargetLookup.Refutation source cmd) (ts : Catalog)
    (bound : TargetLookup.Covers w.miss.lookup.tables ts w.miss.schema) :
    ¬ Nonempty (Certificate p ts state cmd) :=
  w.projected p ts state bound

example : ¬ Nonempty (Certificate p [] state
    ⟨.relation ⟨"absent",none,none⟩ [], false,.stdout,[],none⟩) := by
  rintro ⟨c⟩
  obtain ⟨_,mem,_⟩ := Required.relation ⟨_,_,_,_,_,_,c.transfer⟩
  exact List.not_mem_nil mem

end SQLean.Tests.CopyTargets
