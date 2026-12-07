import SQLean.SelectContract.Profile

namespace SQLean.CollationVersionContract
open Advanced

def profileName := "sqlean-pg16-collation-version-v0.1"

structure Row where
  oid : Nat
  schema : Name
  name : Name
  owner : Name
  encoding : Option String
  provider : String
  stored : Option String
  actual : Option String
  observed : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  encoding : String
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usable : List Name
  searchPath : List Name
  collations : List Row
  deriving Repr, BEq, DecidableEq, Inhabited

def legal (s : State) : Bool :=
  !s.database.isEmpty && !s.encoding.isEmpty && s.schemas.Nodup && s.usable.Nodup && s.searchPath.Nodup &&
  s.usable.all s.schemas.contains && s.searchPath.all s.usable.contains && (s.collations.map Row.oid).Nodup &&
  (s.collations.map fun r => (r.schema,r.name,r.encoding)).Nodup &&
  s.collations.all (fun r => r.oid > 0 && r.oid < 4294967296 && s.schemas.contains r.schema &&
    !r.name.isEmpty && !r.owner.isEmpty && r.encoding.all (!·.isEmpty) &&
    (if r.oid == 100 then r.schema == "pg_catalog" && r.name == "default" && r.provider == "d"
     else ["c","i"].contains r.provider))

/-- PostgreSQL tries the database encoding and then the encoding-independent
entry within each namespace before advancing to the next namespace. -/
def resolve (s : State) (ref : ConstraintRef) : Option Row :=
  let path := ref.schema.map (fun ns => [ns]) |>.getD s.searchPath
  path.findSome? fun ns =>
    let named := s.collations.filter (fun r => r.schema == ns && r.name == ref.name)
    (named.find? (·.encoding == some s.encoding)).orElse (fun _ => named.find? (·.encoding.isNone))

def updated (s : State) (found : Row) : State :=
  {s with collations := s.collations.map (fun r => if r.oid == found.oid then {r with stored := found.actual} else r)}

structure Certificate (inventory : Option State) (ref : ConstraintRef) where
  before : State
  supplied : inventory = some before
  input : legal before = true
  location : ref.database.all (· == before.database) = true
  usage : ref.schema.all (fun ns => before.superuser || before.usable.contains ns) = true
  found : Row
  resolved : resolve before ref = some found
  ordinary : found.oid ≠ 100
  owner : before.superuser = true ∨ found.owner ∈ before.ownedRoles
  observation : found.observed = true
  compatible : found.stored.isSome = found.actual.isSome
  after : State
  transition : after = updated before found
  output : legal after = true

end SQLean.CollationVersionContract
