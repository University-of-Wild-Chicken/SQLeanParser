import SQLean.TransactionPrerequisites

namespace SQLean.Tests.TransactionPrerequisites
open Advanced SQLean.TransactionPrerequisites

private def lock : Advanced.Statement :=
  .transactionControl (.lockTable {name := "r"} [{name := "r", inheritance := .only}] .share true)

#guard (inspect? "{\"tables\":[]}" lock).isSome
#guard (inspect? "{\"tables\":[],\"rawModeVariables\":[]}" lock).isSome
#guard (inspect? "{\"tables\":[],\"transactionControl\":{}}" lock).isNone
#guard (inspect? "{\"tables\":[]}" (.twoPhase (.finish false "g"))).isSome
#guard (inspect? "{\"tables\":[]}" (.twoPhase (.prepare "g"))).isNone

example (cert : TransactionControlContract.Certificate tables ctx (.lockTable first rest mode nowait)) :
    ∃ state, ctx = some state ∧ state.transaction = .active := lock_requires_active cert

example (cert : TransactionControlContract.Certificate tables ctx (.setConstraints targets deferred)) :
    ∃ state, ctx = some state ∧ state.transaction ≠ .failed := constraints_require_live cert

example (cert : TwoPhaseContract.Certificate tx site (.finish commit gid)) :
    tx = .idle := (finish_requires_inventory cert).1

end SQLean.Tests.TransactionPrerequisites
