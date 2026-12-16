import SQLean.InitialCatalog.Replication
import SQLean.TablespaceContract.Spec

/-! Initial, top-level DDL with a local prerequisite failure. Neither
outcome depends on the existence of a publisher or a remote database. -/
namespace SQLean.InitialCatalog.Standalone
open Advanced

def profileName := "sqlean-pg16-standalone-inputs-v0.1"

/-- Decimal libpq ports without whitespace, service options or fallback
hosts. The bound keeps conversion within int and avoids overlong tokens. -/
def invalidPort (info : String) : Bool := Id.run do
  let ["port",port] := info.splitOn "=" | return false
  let neg := port.startsWith "-"
  let digits := if neg then (port.drop 1).toString else port
  unless digits.length ≤ 9 && !digits.isEmpty && digits.toList.all Char.isDigit do return false
  let some n := digits.toNat? | return false
  return neg || n == 0 || n > 65535

def legalSlot (n : Name) : Bool := ReplicationContract.nameOK n &&
  n.toList.all (fun c => (c ≥ 'a' && c ≤ 'z') || c.isDigit || c == '_')

def absentDirectory (loc : String) : Bool :=
  loc.startsWith "/no/" && TablespaceContract.canonicalLocation loc &&
  ((loc.splitOn "/").drop 1).all fun part =>
    part.utf8ByteSize ≤ 255 && part.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

inductive Refuted : Advanced.Statement → String → Prop where
  | port (slot : legalSlot sub = true) (publication : ReplicationContract.nameOK pub = true)
      (bad : invalidPort conn = true) :
      Refuted (.replicationDDL (.subscriptionCreate sub conn [pub] [])) "08006"
  | location (name : TableNamespace.idOK n = true) (ordinary : n.startsWith "pg_" = false)
      (absent : absentDirectory loc = true) :
      Refuted (.tablespaceDDL ⟨n,.create none loc []⟩) "58P01"

def decide? : (s : Advanced.Statement) → Option {state // Refuted s state}
  | .replicationDDL (.subscriptionCreate sub conn [pub] []) => do
    if hn : legalSlot sub then
      if hp : ReplicationContract.nameOK pub then
        if hc : invalidPort conn then return ⟨_,.port hn hp hc⟩
    none
  | .tablespaceDDL ⟨n,.create none loc []⟩ => do
    if hn : TableNamespace.idOK n then
      if hr : n.startsWith "pg_" = false then
        if hl : absentDirectory loc then return ⟨_,.location hn hr hl⟩
    none
  | _ => none

end SQLean.InitialCatalog.Standalone
