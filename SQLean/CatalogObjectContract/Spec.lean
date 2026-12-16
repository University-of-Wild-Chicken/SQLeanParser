import SQLean.RenameContract.Spec

namespace SQLean.CatalogObjectContract
open Advanced
abbrev Address := SecurityLabelContract.Address
abbrev Object := ObjectOwnerContract.Object
abbrev Result := RenameContract.Result

structure TypePair where
  oid : Nat
  first : Nat
  second : Nat
  deriving Repr, BEq, Inhabited

structure Description where
  address : Address
  value : String
  deriving Repr, BEq, Inhabited

/-- The ACL arrays retain PostgreSQL's per-object and per-column subId. -/
structure Membership where
  address : Address
  extension : Option Nat
  acl : List (Nat × List String)
  initialAcl : List (Nat × List String)
  deriving Repr, BEq, Inhabited

structure State where
  inventory : RenameContract.State
  closedNames : List (String × Name)
  casts : List TypePair
  transforms : List TypePair
  loCompatPrivileges : Bool
  descriptions : List Description
  membership : List Membership
  deriving Repr, BEq, Inhabited

structure Output where
  descriptions : List Description
  membership : List Membership
  deriving Repr, BEq, Inhabited

def project (s : State) : Output := ⟨s.descriptions,s.membership⟩

private def known : Option α → Result α
  | some x => pure x | none => throw .outside

private def need (b : Bool) (e : String) : Result Unit := unless b do throw (.sql e)
private def inside (b : Bool) : Result Unit := unless b do throw .outside

private def pairsLegal (s : State) (pairs : List TypePair) (second : String) :=
  (pairs.map (·.oid)).Nodup && (pairs.map fun p => (p.first,p.second)).Nodup &&
  pairs.all (fun p => 0 < p.oid && p.oid < 4294967296 &&
    (RenameContract.object? s.inventory "pg_type" p.first).isSome && (RenameContract.object? s.inventory second p.second).isSome)

def legal (s : State) :=
  RenameContract.legal s.inventory && s.closedNames.Nodup &&
  pairsLegal s s.casts "pg_type" && pairsLegal s s.transforms "pg_language" &&
  (s.descriptions.map (·.address)).Nodup && s.descriptions.all (fun d => !d.value.isEmpty &&
    !d.value.contains (Char.ofNat 0) && d.address.oid > 0) &&
  (s.membership.map (·.address)).Nodup && s.membership.all (fun m => m.address.oid > 0 && m.address.subId == 0 &&
    m.extension.all (fun e => (RenameContract.object? s.inventory "pg_extension" e).isSome) &&
    (m.acl.map Prod.fst).Nodup && (m.initialAcl.map Prod.fst).Nodup)

def address (o : Object) : Address := ⟨o.catalog,o.oid,0⟩

/-- A catalog identity can be writable through a parent relation, either cast
endpoint, or the transform type. Some catalogs reserve ownership to superusers. -/
structure Bound where
  address : Address
  authorized : Bool

def owns (s : State) (o : Object) : Bool :=
  s.inventory.owners.roles.any (fun r => r.name == s.inventory.owners.actor && r.superuser) ||
  s.inventory.owners.roles.any (fun r => r.name == o.owner && (r.inherited || r.name == s.inventory.owners.actor))

private def superuser (s : State) := s.inventory.owners.roles.any (fun r => r.name == s.inventory.owners.actor && r.superuser)

private def ordinary (s : State) (o : Object) : Bound := ⟨address o, owns s o⟩

private def typeObject (s : State) := RenameContract.typeObject s.inventory

private def resolveNamed (s : State) (catalog : String) (ns : Bool) (ids : List Name)
    (failure : String := "42704") : Result Object := do
  let name ← known ids.getLast?
  inside (s.closedNames.contains (catalog,name))
  match ids.reverse with
  | _ :: schema :: tail =>
    inside (ns && tail.length ≤ 1)
    if let [db] := tail then need (db == s.inventory.owners.database) "0A000"
    inside (s.inventory.owners.usableSchemas.contains schema)
  | _ => pure ()
  if let some o := ObjectOwnerContract.lookup s.inventory.owners catalog ns ids (fun _ => true) then return o
  -- Collation names can have an encoding-specific and a database-independent entry.
  if catalog == "pg_collation" then throw .outside
  throw (.sql failure)

private def attachment (s : State) (cat : String) (parent : Object) (name : Name) : Result Bound := do
  let some m := s.inventory.members.find? (fun x => x.catalog == cat && x.parent == parent.oid &&
      x.parentCatalog == parent.catalog && x.name == name) | throw (.sql "42704")
  return ⟨⟨m.catalog,m.oid,m.subId⟩,owns s parent⟩

/-- PostgreSQL oidin accepts signed int32 representations and positive uint32 values. -/
def largeObjectOid (token : String) : Result Nat :=
  (largeObjectOidValue token).mapError RenameContract.Issue.sql

def resolve (s : State) : ObjectReference → Result Bound
  | .named k ids => do
    let cat := SecurityLabelContract.catalogOf k
    -- Plain relations, columns, role comments and shared database handling use CommentContract.
    inside (cat != "pg_class" && cat != "pg_authid" && cat != "pg_database")
    let ns := [.collation,.conversion,.statistics,.tsParser,.tsTemplate,.tsDictionary,.tsConfig].contains k
    let o ← resolveNamed s cat ns ids
    return ⟨address o, if [.tsParser,.tsTemplate,.accessMethod].contains k then superuser s else owns s o⟩
  | .routine k ids args ordered => do
    inside (ids.getLast?.any (fun n => s.closedNames.contains ("pg_proc",n)))
    return ordinary s (← RenameContract.resolveRoutine s.inventory k ids args ordered)
  | .writtenRoutine k ids ds os => do
    inside (ids.getLast?.any (fun n => s.closedNames.contains ("pg_proc",n)))
    return ordinary s (← RenameContract.resolveWrittenRoutine s.inventory k ids ds os)
  | .writtenOperator id => do
    let left ← id.left.mapM (typeObject s)
    let right ← id.right.mapM (typeObject s)
    let args := [(left.map (·.oid)).getD 0,(right.map (·.oid)).getD 0]
    if let [db,_,_] := id.path then need (db == s.inventory.owners.database) "0A000"
    need (id.path.length ≤ 3) "42601"
    let o ← known (ObjectOwnerContract.lookup s.inventory.owners "pg_operator" true id.path (·.args == args))
    return ordinary s o
  | .typeName dom t => do
    let o ← typeObject s t
    need (!dom || o.kind == "d") "42809"
    return ordinary s o
  | .operator id => do
    let o ← known (ObjectOwnerContract.resolve s.inventory.owners (.operator id))
    return ordinary s o
  | .shortOperator .. => throw (.sql "42601")
  | .operatorGroup cls ref method => do
    let o ← known (ObjectOwnerContract.resolve s.inventory.owners (.operatorGroup cls ref method))
    return ordinary s o
  | .largeObject n => do
    let id ← largeObjectOid n
    let some o := RenameContract.object? s.inventory "pg_largeobject" id | do
      inside (s.closedNames.contains ("pg_largeobject", toString id))
      throw (.sql "42704")
    return ⟨address o, s.loCompatPrivileges || owns s o⟩
  | .constraint dom parent n => do
    let o ← resolveNamed s (if dom then "pg_type" else "pg_class") true parent (if dom then "42704" else "42P01")
    need (!dom || o.kind == "d") "42809"
    attachment s "pg_constraint" o n
  | .attached k parent n => do
    let o ← resolveNamed s "pg_class" true parent "42P01"
    attachment s (match k with | .trigger => "pg_trigger" | .rule => "pg_rewrite" | .policy => "pg_policy") o n
  | .cast a b => do
    let x ← typeObject s a
    let y ← typeObject s b
    let pair ← known (s.casts.find? (fun p => p.first == x.oid && p.second == y.oid))
    return ⟨⟨"pg_cast",pair.oid,0⟩,owns s x || owns s y⟩
  | .transform t lang => do
    let o ← typeObject s t
    let l ← resolveNamed s "pg_language" false [lang]
    let pair ← known (s.transforms.find? (fun p => p.first == o.oid && p.second == l.oid))
    return ⟨⟨"pg_transform",pair.oid,0⟩,owns s o⟩

def target : CatalogObjectCommand → ObjectReference
  | .comment t _ | .extensionMember _ _ t => t

def actionError (cmd : CatalogObjectCommand) : Option String :=
  match cmd with
  | .extensionMember _ _ (.constraint ..) | .extensionMember _ _ (.attached ..)
  | .extensionMember _ _ (.largeObject _) | .extensionMember _ _ (.named .column _) => some "42601"
  | _ => match target cmd with
    | .shortOperator .. => some "42601"
    | .routine .aggregate _ ds os => RenameContract.aggregateArgumentError ds os
    | .named k _ => if (cmd matches .extensionMember ..) && [.database,.extension,.index,.publication,
        .role,.statistics,.subscription,.tablespace].contains k then some "42P17" else none
    | _ => none

def storeComment (s : State) (addr : Address) (v : Option String) : Output :=
  let rows := match v.filter (!·.isEmpty) with
    | none => s.descriptions.filter (·.address != addr)
    | some value => if s.descriptions.any (·.address == addr) then
        s.descriptions.map (fun d => if d.address == addr then {d with value} else d)
      else s.descriptions ++ [⟨addr,value⟩]
  ⟨rows,s.membership⟩

/-- The extended membership path covers non-relation members. Relation extconfig,
per-column ACLs, and the extension's containing schema use ExtensionContract. -/
def changeMembership (s : State) (addr : Address) (ext : Nat) (add : Bool) : Result Output := do
  inside (!["pg_class","pg_namespace"].contains addr.catalog && addr.subId == 0 && addr.oid ≥ 16384)
  let m ← known (s.membership.find? (·.address == addr))
  need (if add then m.extension.isNone else m.extension == some ext) "55000"
  let next := {m with extension := if add then some ext else none, initialAcl := if add then m.acl else []}
  return ⟨s.descriptions,s.membership.map fun row => if row.address == addr then next else row⟩

inductive Transition (s : State) : CatalogObjectCommand → Address → Output → Prop where
  | comment (found : resolve s t = .ok b) (access : b.authorized = true)
      (validText : v.all (fun value : String => !value.contains (Char.ofNat 0)) = true) :
      Transition s (.comment t v) b.address (storeComment s b.address v)
  | member (ext : ObjectOwnerContract.lookup s.inventory.owners "pg_extension" false [n] (fun _ => true) = some e)
      (owner : owns s e = true) (found : resolve s t = .ok b) (access : b.authorized = true)
      (update : changeMembership s b.address e.oid add = .ok result) :
      Transition s (.extensionMember n add t) b.address result

structure Certificate (snapshot : Option State) (cmd : CatalogObjectCommand) where
  before : State
  supplied : snapshot = some before
  input : legal before = true
  grammarAction : actionError cmd = none
  address : Address
  after : Output
  transition : Transition before cmd address after
  output : legal {before with descriptions := after.descriptions, membership := after.membership} = true

theorem not_certified_of_actionError (err : actionError cmd = some code) :
    ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err

end SQLean.CatalogObjectContract
