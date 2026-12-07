import SQLean.MembershipSyntax

namespace SQLean.RoleContract
open Advanced

structure Membership where
  role : Name
  member : Name
  grantor : Name
  admin : Bool
  inheritRole : Bool
  setRole : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Effective membership and direct CREATE grantees on the connected database.
objectClear lists identities known free of cross-database ownership and ACL
dependencies other than the separately represented pg_auth_members rows. -/
structure MembershipGraph where
  edges : List Membership
  objectClear : List Name
  databaseOwner : Name
  databaseCreateGrantees : List Name
  publicDatabaseCreate : Bool
  deriving Repr, BEq, DecidableEq

def Membership.key (e : Membership) := (e.role,e.member,e.grantor)

def MembershipGraph.wellFormed (g : MembershipGraph) (roles : List Name) : Bool :=
  roles.contains g.databaseOwner && roles.contains "pg_database_owner" &&
    g.objectClear.Nodup && g.objectClear.all roles.contains &&
    g.databaseCreateGrantees.Nodup && g.databaseCreateGrantees.all roles.contains &&
    (g.edges.map (·.key)).Nodup && g.edges.all fun e =>
      roles.contains e.role && roles.contains e.member && roles.contains e.grantor && e.role != e.member

def MembershipGraph.attached (g : MembershipGraph) (name : Name) :=
  g.edges.any (fun e => [e.role,e.member,e.grantor].contains name)

def MembershipGraph.clear (g : MembershipGraph) (name : Name) :=
  g.objectClear.contains name && !g.attached name

/-- Closure in the chosen direction. A shortest path without repeated vertices
has no more hops than the number of edges, plus the implicit database-owner edge. -/
def MembershipGraph.closure (g : MembershipGraph) (start : Name) (via : Membership → Bool) : List Name :=
  let extend := fun (seen : List Name) =>
    let found := g.edges.filterMap (fun e => if seen.contains e.member && via e then some e.role else none)
    ((if seen.contains g.databaseOwner then ["pg_database_owner"] else []) ++ found ++ seen).eraseDups
  let rec walk (fuel : Nat) (seen : List Name) := match fuel with
    | 0 => seen
    | more + 1 => let next := extend seen
                  if next.length == seen.length then seen else walk more next
  walk (g.edges.length + 1) [start]

def MembershipGraph.directAdmin (g : MembershipGraph) (name target : Name) :=
  name != target && g.edges.any fun e => e.role == target && e.member == name && e.admin

def MembershipGraph.admin (g : MembershipGraph) (actor target : Name) :=
  actor != target && (g.closure actor (fun _ => true)).any (fun n => g.directAdmin n target)

def MembershipGraph.renamed (g : MembershipGraph) (change : Name → Name) : MembershipGraph :=
  {g with edges := g.edges.map fun e => {e with role := change e.role, member := change e.member, grantor := change e.grantor}
          objectClear := g.objectClear.map change
          databaseOwner := change g.databaseOwner
          databaseCreateGrantees := g.databaseCreateGrantees.map change}

def MembershipGraph.remove (g : MembershipGraph) (name : Name) : MembershipGraph :=
  {g with objectClear := g.objectClear.filter (· != name), databaseCreateGrantees := g.databaseCreateGrantees.filter (· != name)}

def MembershipGraph.find (g : MembershipGraph) (key : Name × Name × Name) := g.edges.find? (·.key == key)

def MembershipGraph.replace (g : MembershipGraph) (key : Name × Name × Name) (new : Option Membership) : MembershipGraph :=
  if g.find key |>.isSome then {g with edges := g.edges.filterMap (fun e => if e.key == key then new else some e)}
  else {g with edges := g.edges ++ new.toList}

def Membership.withFlag (m : Membership) : MembershipFlag × Bool → Membership
  | (.admin,b) => {m with admin := b}
  | (.inheritRole,b) => {m with inheritRole := b}
  | (.setRole,b) => {m with setRole := b}

/-- Remove grants issued solely through ADMIN authority lost at each level.
Each nonempty round removes at least one pg_auth_members row. -/
private def cascadeFrom (target : Name) (fuel : Nat) (rows : List Membership) (issuers : List Name) : List Membership :=
  match fuel with
  | 0 => rows
  | n+1 =>
    let (gone, kept) := rows.partition fun e => e.role == target && issuers.contains e.grantor
    if gone.isEmpty then rows else
      let next := gone.filterMap fun e => if e.admin && !(kept.any fun r => r.role == target && r.member == e.member && r.admin)
        then some e.member else none
      cascadeFrom target n kept next

def MembershipGraph.afterRevoke (g : MembershipGraph) (key : Name × Name × Name) (flag : Option MembershipFlag) : MembershipGraph :=
  let old := g.find key
  let new := flag.bind (fun f => old.map (·.withFlag (f,false)))
  let base := g.replace key new
  if old.any (·.admin) && (flag == none || flag == some .admin) &&
      !(base.edges.any (fun e => e.role == key.1 && e.member == key.2.1 && e.admin)) then
    {base with edges := cascadeFrom key.1 g.edges.length base.edges [key.2.1]}
  else base

def MembershipGraph.updated (g : MembershipGraph) (target member issuer : Name) (defaultInherit : Bool)
    (edit : MembershipEdit) : MembershipGraph :=
  let key := (target,member,issuer)
  let old := g.find key
  match edit with
  | .grant opts =>
    let initial := old.getD ⟨target,member,issuer,false,defaultInherit,true⟩
    g.replace key (some (opts.foldl Membership.withFlag initial))
  | .revoke flag _ => g.afterRevoke key flag

end SQLean.RoleContract
