import SQLean.DestinationSources

namespace SQLean.Tests.DestinationSources
open Advanced SelectContract CopyContract.TargetLookup CopyContract.Required
open SQLean.DestinationSources

-- Neither a guarded destination nor WITH NO DATA skips source analysis.
example (miss : Missing source (Read q))
    (complete : Complete miss.lookup.tables miss.schema st) :
    ¬ Nonempty (MaterializationContract.Certificate p st
      (.create mv true ns n aliases q false)) :=
  (excludesCreate (mode := .create) miss).1 p st complete

example (miss : Missing source (Read q))
    (complete : Complete miss.lookup.tables miss.schema i.materialization) :
    ¬ Nonempty (ExplainContract.CommandCertificate i opts
      (.materialization (.create mv g ns n aliases q data))) :=
  (excludesCreate (mode := QueryMaterialization.explainMode opts) miss).2 i opts rfl complete

example {c : QueryInto} (miss : Missing source (Read c.query))
    (complete : Complete miss.lookup.tables miss.schema st) :
    ¬ Nonempty (QueryMaterialization.Certificate p st site c mode) :=
  excludesQuery miss p st site complete

example (l : ClosedAlter.Lookup src name) (complete : Complete l.tables ns st) :
    ¬ Nonempty (MaterializationContract.Certificate p st (.refresh concurrent ns name data)) :=
  (excludesRefresh l).1 p st complete

-- EXPLAIN REFRESH handles an ordinary utility command without opening the target.
example (valid : CursorContract.nameValid n = true) :
    ExplainContract.ChildValid i opts (.materialization (.refresh false none n true)) none :=
  .refresh (by simp [valid])

end SQLean.Tests.DestinationSources
