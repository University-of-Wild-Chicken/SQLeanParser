import SQLean.TransactionModes

namespace SQLean.Tests.TransactionModes
open Advanced TransactionContract TransactionContract.Modes

private def fresh : Environment := ⟨{},.active {}⟩
private def late : Environment := ⟨{},.active {snapshotTaken := true}⟩
private def nested : Environment := ⟨{},.active {savepoints := [⟨"a",{}⟩]}⟩
private def aborted : Environment := ⟨{},.failed {}⟩

private def outcome (env : Environment) (req : Request) : String :=
  match (Modes.check env req).result with
  | .error code => code
  | .ok .idle => "idle"
  | .ok (.active b) => if b.current.readOnly then "read" else "write"
  | .ok (.failed _) => "failed"

#guard outcome fresh (.modes [.readOnly true,.readOnly false]) == "write"
#guard outcome late (.modes [.readOnly true,.readOnly false]) == "25001"
#guard outcome late (.modes [.readOnly false,.readOnly true]) == "read"
#guard outcome nested (.modes [.readOnly true,.readOnly false]) == "25001"
#guard outcome nested (.modes [.isolation .readCommitted]) == "write"
#guard outcome nested (.modes [.isolation .readUncommitted]) == "25001"
#guard outcome late (.modes [.deferrable false]) == "25001"
#guard outcome nested (.setting .deferrable .fromCurrent) == "25001"
#guard outcome late (.setting .isolation .fromCurrent) == "write"
#guard outcome late (.setting .readOnly (.values [.text "Ye"])) == "read"
#guard outcome late (.setting .readOnly (.values [.text "o"])) == "22023"
#guard outcome late (.setting .deferrable .defaultValue) == "0A000"
#guard outcome aborted (.setting .isolation .defaultValue) == "25P02"
#guard outcome {} (.modes [.readOnly true]) == "idle"
#guard (Modes.read? (.special .session (.transaction true [.deferrable true]))).isNone
#guard (Modes.read? (.assign .implicit ["x","transaction_isolation"] .defaultValue)).isNone
#guard (Modes.read? (.special .implicit (.transaction false []))).isNone
#guard (Modes.read? (.assign .localScope ["TRANSACTION_READ_ONLY"] .fromCurrent)).isSome
#guard (Modes.read? (.reset "default_transaction_read_only")).isNone

end SQLean.Tests.TransactionModes
