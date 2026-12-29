import SQLean.SessionPrerequisites

namespace SQLean.Tests.SessionPrerequisites
open Advanced SessionGucContract

example (known : mode ∈ isolationModes) :
    ∃ code, snapshotError .implicit "value_1" taken (some mode) = some code :=
  snapshot_defect_rejected rfl taken known

example (checked : SQLean.SessionPrerequisites.Report source (.special scope (.snapshot token)))
    (bad : checked.invalidSnapshot = true) (known : mode ∈ isolationModes) :
    ∃ code, snapshotError scope token taken (some mode) = some code :=
  checked.snapshot bad taken known

example (checked : SQLean.SessionPrerequisites.Report source (.special scope (.snapshot token)))
    (bad : checked.invalidSnapshot = true) (known : isolationDisplay s = some mode) (allowed : mode ∈ isolationModes) :
    ¬ Nonempty (Certificate s (.special scope (.snapshot token)) site) :=
  checked.excludes bad known allowed

example (checked : SQLean.SessionPrerequisites.Report source (.reset n))
    (bad : checked.invalidReset = true) : ¬ Nonempty (Certificate s (.reset n) site) :=
  checked.reset_excludes bad

#guard resetDefect (.reset "TRANSACTION_ISOLATION")
#guard !resetDefect (.reset "default_transaction_isolation")
#guard !malformedSnapshot "00000003-0000001A-1"
#guard (snapshotError .implicit "value_1" false none).isNone
#guard snapshotError .implicit "value_1" true (some "read committed") == some "25001"
#guard snapshotError .localScope "value_1" true (some "repeatable read") == some "0A000"
#guard snapshotError .implicit "value_1" false (some "read committed") == some "0A000"
#guard snapshotError .implicit "value_1" false (some "serializable") == some "22023"
#guard (SQLean.SessionPrerequisites.describe (.assign .implicit ["a","b"] (.values [.text "t",.text "f"]))).names == ["a.b"]
#guard (SQLean.SessionPrerequisites.inspect? "{\"tables\":[]}" (.show "s")).isSome
#guard (SQLean.SessionPrerequisites.inspect? "{\"tables\":[],\"sessionSettings\":{}}" (.show "s")).isNone

end SQLean.Tests.SessionPrerequisites
