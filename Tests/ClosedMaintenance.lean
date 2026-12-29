import SQLean.MaintenanceContract.TargetLookup

namespace SQLean.Tests
open Advanced MaintenanceContract

example {source cmd} (miss : TargetLookup.Missing source cmd) (s a phase)
    (covered : TargetLookup.Covers miss.lookup.tables s miss.target.relation) :
    ¬ Nonempty (Targets.Certificate s a phase cmd) :=
  miss.noSkip s a phase covered cmd miss.member

example {source cmd} (miss : TargetLookup.Missing source cmd) (s phase)
    (covered : TargetLookup.Covers miss.lookup.tables s miss.target.relation) :
    ¬ Nonempty (Certificate (some s) phase cmd) :=
  miss.impossible s phase covered cmd miss.member

example {source cmd} (miss : TargetLookup.IndexMissing source cmd) (s reg phase)
    (objects : TargetLookup.Covers miss.lookup.tables s miss.relation)
    (indexes : TargetLookup.CoversIndexes miss.lookup.tables s reg miss.relation) :
    ¬ Nonempty (Indexes.Certificate (some s) (some reg) phase cmd) :=
  miss.impossible s reg phase objects indexes cmd miss.required

example (opts) : Indexes.requiredRelation? (.reindex opts (.schema "absent")) = none := rfl
example (opts) : Indexes.requiredRelation? (.cluster opts none) = none := rfl

end SQLean.Tests
