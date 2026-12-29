import SQLean.TransactionControl.Actions

namespace SQLean.Tests.TransactionActions
open Advanced TransactionControlContract TransactionControlContract.Actions

private def active : Facts := { phase := some .active, database := some "demo" }
private def absent : TableNamespace.State := ⟨"public",["public","pg_catalog","closed"],
  ["pg_catalog","public"],["public"],[],[]⟩
private def lock (ns : Option String) (db : Option String := none) : TransactionControl :=
  .lockTable ⟨"orders",ns,db,.only⟩ [] .exclusive true

example : plan {} (.setConstraints none true) = some (.timing true) := by decide
example : plan {} (.setConstraints none false) = none := by decide
example : plan active (.setConstraints none false) = none := by decide
example : plan {phase := some .idle} (.setConstraints none false) = some (.timing false) := by decide
example : plan {phase := some .failed} (.setConstraints none true) = some (.refuse "25P02") := by decide
example : plan {phase := some .idle} (lock "missing" "other") = some (.refuse "25P01") := by decide
example : plan {active with names := some absent} (lock none) = some (.refuse "42P01") := by decide
example : plan {active with names := some absent} (lock "missing") = some (.refuse "3F000") := by decide
example : plan {active with names := some absent} (lock "closed") = none := by decide
example : plan {active with names := some absent} (lock "pg_temp") = none := by decide
example : plan active (lock "missing" "other") = some (.refuse "0A000") := by decide
example : plan active (lock "public" "demo") = none := by decide
example : plan {names := some absent} (lock none) = none := by decide

example (h : Agree f s) (bad : plan f cmd = some (.refuse code)) :
    ¬ Nonempty (Certificate tables (some s) cmd) := by
  rintro ⟨⟨before,given,_,_,transition,_⟩⟩
  cases given
  exact excludes h bad transition

example (h : Agree f s) (valid : consistent tables s = true) (ordinary : ordinaryConstraints s = true)
    (ok : plan f cmd = some (.timing defer)) : Nonempty (Certificate tables (some s) cmd) :=
  ⟨complete h valid ordinary ok⟩

end SQLean.Tests.TransactionActions

