import SQLean.DatabaseContract.Spec
namespace SQLean.TablespaceContract
open Advanced
def profileName := "sqlean-pg16-tablespace-ddl-v0.1"

structure Grant where
  grantee : Option Name
  grantor : Name
  grantable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Row where
  name : Name
  owner : Name
  location : String
  pinned : Bool
  occupied : Bool
  options : List TablespaceOption
  acl : Option (List Grant)
  comment : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  entries : List Row
  locations : List String
  maxIoConcurrency : Nat
  externalObjectClear : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

def free (s : State) := s.externalObjectClear.filter fun n => !s.entries.any (fun row =>
  n == row.owner || row.acl.any (fun grants => grants.any (fun g => g.grantor == n || g.grantee == some n)))

def canonicalLocation (s : String) := s.startsWith "/" && !s.contains (Char.ofNat 0) && s.utf8ByteSize ≤ 900 &&
  ((s.splitOn "/").drop 1).all (fun part => !part.isEmpty && part != "." && part != "..")

private def digitsIn (radix : Nat) (digits : String) : Option Nat := do
  guard (!digits.isEmpty)
  let mut n := 0
  for c in digits.toLower.toList do
    let digit := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else radix
    guard (digit < radix)
    n := n * radix + digit
  return n

/-- PostgreSQL first scans a base-zero integer. Decimal points can
trigger a second pass through the real parser, followed by nearest-even
rounding. Restrict that path to exactly representable quarter steps. -/
private def ioOption (cap : Nat) (negative : Bool) (text : String) : Option Bool := Id.run do
  let within := fun n => (!negative || n == 0) && decide (n ≤ cap)
  if text.toLower.startsWith "0x" then
    let digits := (text.drop 2).toString
    if digits.isEmpty then return some false
    return (digitsIn 16 digits).map within
  match text.splitOn "." with
  | [whole] =>
    if !whole.toList.all Char.isDigit then return none
    let base := if whole.startsWith "0" then 8 else 10
    return some ((digitsIn base whole).any within)
  | [whole,fraction] =>
    if whole.length > 6 || fraction.length > 6 then return none
    let some n := whole.toNat? | return none
    let some frac := fraction.toNat? | return none
    if whole.startsWith "0" && (digitsIn 8 whole).isNone then return some false
    let scale := 10 ^ fraction.length
    if frac * 4 % scale != 0 then return none
    let up := frac * 2 > scale || (frac * 2 == scale && n % 2 == 1)
    return some (within (if up then n+1 else n))
  | _ => return none

/-- Signed plain decimal spellings and conservative finite real magnitudes.
Other PostgreSQL numeric input forms require float8 or GUC input semantics. -/
def optionOK (cap : Nat) (o : TablespaceOption) : Option Bool := Id.run do
  if o.optionNamespace.isSome then return some false
  let cost := ["random_page_cost","seq_page_cost"].contains o.name
  let io := ["effective_io_concurrency","maintenance_io_concurrency"].contains o.name
  unless cost || io do return some false
  let some orig := o.value | return some false
  let orig := orig.trimAscii.toString
  let negative := orig.startsWith "-"
  let text := if negative || orig.startsWith "+" then (orig.drop 1).toString else orig
  if text.isEmpty || text.utf8ByteSize > 48 then return none
  if io then return ioOption cap negative text
  let parts := text.splitOn "."
  if parts.length > 2 || !parts.all (fun p => p.toList.all Char.isDigit) then return none
  let all := String.join parts
  if all.isEmpty then return none
  return some (!negative || all.toList.all (· == '0'))

def legal (s : State) (ctx : RoleContract.State) := Id.run do
  let rows := s.entries
  let known := ctx.schema.roles.contains
  return ctx.wellFormed && ctx.roles.memberships.any (fun g =>
      g.objectClear.all (free s).contains && (free s).all g.objectClear.contains) &&
    (s.maxIoConcurrency == 0 || s.maxIoConcurrency == 1000) &&
    s.locations.Nodup && s.locations.all (fun loc => canonicalLocation loc && !loc.contains '\'') &&
    s.externalObjectClear.Nodup && s.externalObjectClear.all known && (rows.map (·.name)).Nodup &&
    ((rows.filter (!·.pinned)).map (·.location)).Nodup &&
    rows.all (fun e => SchemaContract.catalogName e.name && known e.owner && (e.pinned == e.location.isEmpty) &&
      (e.pinned || (canonicalLocation e.location && !e.location.contains '\'')) && (e.options.map (·.name)).Nodup &&
      e.options.all (fun o => optionOK s.maxIoConcurrency o == some true) && e.comment.all (fun c => !c.isEmpty && !c.contains (Char.ofNat 0)) &&
      e.acl.all (fun gs => (gs.map (fun g => (g.grantee,g.grantor))).Nodup &&
        gs.all (fun g => g.grantee.all known && known g.grantor && (!g.grantable || g.grantee.isSome)))) &&
    ctx.roles.settings.all (fun cfg => cfg.databaseInfo.all (fun db => db.entries.all
      (fun entry => rows.any (fun row => row.name == entry.layout.tablespace && row.occupied))))

def alignedRoles (s : State) (ctx : RoleContract.State) : RoleContract.State :=
  match ctx.roles.memberships with
  | none => ctx
  | some old =>
    let g := {old with objectClear := free s}
    {ctx with roles := {ctx.roles with memberships := some g, entries := ctx.roles.entries.map fun e => {e with dropClear := g.clear e.name}}}

def updatedRoles (s : State) (ctx : RoleContract.State) (cmd : TablespaceDDL) : RoleContract.State :=
  let roles := alignedRoles s ctx
  match cmd.edit with
  | .rename fresh =>
    let change := fun (e : DatabaseEntry) => if e.layout.tablespace == cmd.name then {e with layout := {e.layout with tablespace := fresh}} else e
    {roles with roles := {roles.roles with settings := roles.roles.settings.map fun cfg =>
      {cfg with databaseInfo := cfg.databaseInfo.map (fun db => {db with entries := db.entries.map change})}}}
  | _ => roles

def options (old newOptions : List TablespaceOption) (reset : Bool) :=
  old.filter (fun o => !newOptions.any (fun n => n.optionNamespace.isNone && n.name == o.name)) ++ if reset then [] else newOptions

def substitute (acl : List Grant) (old fresh : Name) : List Grant :=
  let move := fun (n : Name) => if n == old then fresh else n
  acl.foldl (fun soFar a => Id.run do
    let a := {a with grantee := a.grantee.map move, grantor := move a.grantor}
    let same := fun (g : Grant) => a.grantee == g.grantee && a.grantor == g.grantor
    if soFar.any same then return soFar.map (fun g => if same g then {g with grantable := g.grantable || a.grantable} else g)
    return soFar ++ [a]) []

def updated (s : State) (name : Name) (f : Row → Row) : State :=
  {s with entries := s.entries.map (fun e => if e.name == name then f e else e)}

def optionRules (s : State) (os : List TablespaceOption) (reset : Bool) :=
  if reset then os.all (·.value.isNone) else (os.map (·.name)).Nodup && os.all (fun o => optionOK s.maxIoConcurrency o == some true)

inductive Transition (s : State) (ctx : RoleContract.State) (actor : RoleContract.Entry) : TablespaceDDL → State → Prop where
  | create (super : actor.flags.contains .superuser = true)
      (ownerBound : RoleContract.targetName ctx (auth.getD .currentUser) = some owner) (known : owner ∈ ctx.schema.roles)
      (fresh : s.entries.any (·.name == name) = false) (ordinary : SchemaContract.catalogName name && !name.startsWith "pg_")
      (location : loc ∈ s.locations) (unused : s.entries.any (·.location == loc) = false) (fields : optionRules s os false = true) :
      Transition s ctx actor ⟨name,.create auth loc os⟩ {s with entries := s.entries ++ [⟨name,owner,loc,false,false,os,none,none⟩]}
  | edit (bound : e ∈ s.entries) (owned : DatabaseContract.canOwn ctx actor e.owner = true)
      (nonempty : os ≠ []) (fields : optionRules s os reset = true) :
      Transition s ctx actor ⟨e.name,.options reset os⟩ (updated s e.name (fun r => {r with options := options r.options os reset}))
  | rename (bound : e ∈ s.entries) (owned : DatabaseContract.canOwn ctx actor e.owner = true)
      (fresh : s.entries.any (·.name == newName) = false) (ordinary : SchemaContract.catalogName newName && !newName.startsWith "pg_") :
      Transition s ctx actor ⟨e.name,.rename newName⟩ (updated s e.name (fun r => {r with name := newName}))
  | owner (bound : e ∈ s.entries) (target : RoleContract.targetName ctx role = some newOwner) (known : newOwner ∈ ctx.schema.roles)
      (auth : newOwner = e.owner ∨ (DatabaseContract.canOwn ctx actor e.owner = true ∧ (newOwner = actor.name ∨ newOwner ∈ ctx.schema.settableRoles))) :
      Transition s ctx actor ⟨e.name,.owner role⟩ (updated s e.name (fun r => {r with owner := newOwner, acl := r.acl.map (substitute · r.owner newOwner)}))
  | drop (bound : e ∈ s.entries) (owned : DatabaseContract.canOwn ctx actor e.owner = true)
      (userSpace : e.pinned = false) (clear : e.occupied = false) :
      Transition s ctx actor ⟨e.name,.drop guarded⟩ {s with entries := s.entries.filter (·.name != e.name)}
  | missing (absent : s.entries.any (·.name == name) = false) : Transition s ctx actor ⟨name,.drop true⟩ s

theorem option_failure_excludes (rejected : optionRules s os reset = false)
    (step : Transition s ctx actor ⟨name,.options reset os⟩ after) : False := by
  cases step with
  | edit _ _ _ fields =>
    rw [rejected] at fields
    contradiction

structure Certificate (schema : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (state : Option State) (cmd : TablespaceDDL) where
  ctx : RoleContract.State
  schemas : schema = some ctx.schema
  roleData : roles = some ctx.roles
  before : State
  supplied : state = some before
  input : legal before ctx = true
  actor : RoleContract.Entry
  session : ctx.lookup ctx.schema.currentUser = some actor
  after : State
  step : Transition before ctx actor cmd after
  output : legal after (updatedRoles after ctx cmd) = true
end SQLean.TablespaceContract
