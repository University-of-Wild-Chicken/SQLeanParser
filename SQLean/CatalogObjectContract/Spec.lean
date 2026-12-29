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
  /-- Complete negative/positive observations for specified endpoint
  pairs, independently of the positive pg_cast and pg_transform rows. -/
  closedCasts? : Option (List (Nat × Nat)) := none
  closedTransforms? : Option (List (Nat × Nat)) := none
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

private def closedPairs (s : State) (pairs : List (Nat × Nat)) (second : String) : Bool :=
  pairs.Nodup && pairs.all (fun p => (RenameContract.object? s.inventory "pg_type" p.1).isSome &&
    (RenameContract.object? s.inventory second p.2).isSome)

def legal (s : State) :=
  RenameContract.legal s.inventory && s.closedNames.Nodup &&
  s.closedCasts?.all (fun ps => closedPairs s ps "pg_type") &&
  s.closedTransforms?.all (fun ps => closedPairs s ps "pg_language") &&
  pairsLegal s s.casts "pg_type" && pairsLegal s s.transforms "pg_language" &&
  (s.descriptions.map (·.address)).Nodup && s.descriptions.all (fun d => !d.value.isEmpty &&
    !d.value.contains (Char.ofNat 0) && d.address.oid > 0) &&
  (s.membership.map (·.address)).Nodup && s.membership.all (fun m => m.address.oid > 0 && m.address.subId == 0 &&
    m.extension.all (fun e => (RenameContract.object? s.inventory "pg_extension" e).isSome) &&
    (m.acl.map Prod.fst).Nodup && (m.initialAcl.map Prod.fst).Nodup)

def relabel (s : State) (f : Object → Option Name) : State :=
  {s with inventory := {s.inventory with owners := ObjectOwnerContract.relabel s.inventory.owners f}}

theorem relabel_id (s : State) (f : Object → Option Name) (cat : String) (id : Nat) :
    (RenameContract.object? (relabel s f).inventory cat id).isSome =
    (RenameContract.object? s.inventory cat id).isSome := by
  simp only [RenameContract.object?,relabel,ObjectOwnerContract.relabel,List.find?_map,Option.isSome_map]
  rfl

theorem legal_owners {s : State} (valid : legal s = true) :
    ObjectOwnerContract.legal s.inventory.owners = true := by
  simp only [legal,RenameContract.legal,Bool.and_eq_true] at valid
  repeat' first | exact valid | replace valid := valid.1

/-- A schema change keeps every dependent OID registered. -/
theorem legal_relabel {s : State} (valid : legal s = true) (f : Object → Option Name)
    (owners : ObjectOwnerContract.legal (ObjectOwnerContract.relabel s.inventory.owners f) = true) :
    legal (relabel s f) = true := by
  change ObjectOwnerContract.legal (relabel s f).inventory.owners = true at owners
  have prior := legal_owners valid
  simp only [legal,RenameContract.legal,pairsLegal,closedPairs,relabel_id,owners,prior] at valid ⊢
  exact valid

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
  if s.inventory.owners.closedNames?.isSome then
    return ← RenameContract.ownerLookup (ObjectOwnerContract.closedObject s.inventory.owners catalog ns ids)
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

/-- Array bounds request the implicit array of a resolved element type.
A domain over an array is itself named without such a suffix. A scalar
spelling such as INT can resolve to a replacement domain, so we cannot
rule it out from its syntax alone. -/
def arrayDomain : ObjectReference → Bool
  | .typeName true (.named t) | .typeName true (.modified t ..) => t.lookupType.name.isArray
  | _ => false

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
    need (!arrayDomain (.typeName dom t) && (!dom || o.kind == "d")) "42809"
    return ordinary s o
  | .operator id => do
    let o ← known (ObjectOwnerContract.resolve s.inventory.owners (.operator id))
    return ordinary s o
  | .shortOperator .. => throw (.sql "42601")
  | .operatorGroup cls ref method => do
    let o ← RenameContract.ownerLookup
      (ObjectOwnerContract.resolveOwner s.inventory.owners (.operatorGroup cls ref method))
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
    let some pair := s.casts.find? (fun p => p.first == x.oid && p.second == y.oid) | do
      inside (s.closedCasts?.any (·.contains (x.oid,y.oid)))
      throw (.sql "42704")
    return ⟨⟨"pg_cast",pair.oid,0⟩,owns s x || owns s y⟩
  | .transform t lang => do
    let o ← typeObject s t
    let l ← resolveNamed s "pg_language" false [lang]
    let some pair := s.transforms.find? (fun p => p.first == o.oid && p.second == l.oid) | do
      inside (s.closedTransforms?.any (·.contains (o.oid,l.oid)))
      throw (.sql "42704")
    return ⟨⟨"pg_transform",pair.oid,0⟩,owns s o⟩

/-- A failure before reaching the omitted pair or attachment table is
observable even without those rows. A large object's compatibility flag
can only waive the ownership test, never veto it. -/
def fixedByOwners (s : State) : ObjectReference → Bool
  | .constraint dom path _ =>
    match resolveNamed s (if dom then "pg_type" else "pg_class") true path
        (if dom then "42704" else "42P01") with
    | .error _ => true
    | .ok o => dom && o.kind != "d"
  | .attached _ path _ => !(resolveNamed s "pg_class" true path "42P01").isOk
  | .cast a b => !(typeObject s a).isOk || !(typeObject s b).isOk
  | .transform t lang => !(typeObject s t).isOk || !(resolveNamed s "pg_language" false [lang]).isOk
  | .largeObject n =>
    match largeObjectOid n with
    | .error _ => true
    | .ok id => s.closedNames.contains ("pg_largeobject",toString id) &&
      (RenameContract.object? s.inventory "pg_largeobject" id).all (owns s)
  | _ => false

/-- The same first failing lookup, or the same authorized address, in
every completion of the owner inventory. The complete resolver determines
which error takes precedence when both endpoints fail. -/
theorem resolve_fixed {s f : State} (owners : s.inventory.owners = f.inventory.owners)
    (names : s.closedNames = f.closedNames) (ok : fixedByOwners f t = true) :
    resolve s t = resolve f t := by
  have named : @resolveNamed s = @resolveNamed f := by
    funext cat ns path failure
    simp only [resolveNamed,owners,names]
  have ty : typeObject s = typeObject f := by
    have h : typeObject s = typeObject {s with inventory := {s.inventory with owners := f.inventory.owners}} := by
      rw [← owners]
    exact h
  have obj : RenameContract.object? s.inventory = RenameContract.object? f.inventory := by
    funext cat id
    simp only [RenameContract.object?,owners]
  have auth : owns s = owns f := by funext o; simp only [owns,owners]
  cases t <;> try contradiction
  case constraint dom path _ =>
    cases h : resolveNamed f (if dom then "pg_type" else "pg_class") true path
        (if dom then "42704" else "42P01") with
    | error => simp [resolve,named,h,bind,Except.bind]
    | ok o =>
      simp [fixedByOwners,h] at ok
      obtain ⟨rfl,wrong⟩ := ok
      simp at h
      simp [resolve,named,h,wrong,need,bind,Except.bind]
      rfl
  case attached _ path _ =>
    cases h : resolveNamed f "pg_class" true path "42P01" <;>
      simp [fixedByOwners,h,resolve,named,Except.isOk,Except.toBool,bind,Except.bind] at ok ⊢
  case cast a b =>
    cases x : typeObject f a <;> cases y : typeObject f b <;>
      simp [fixedByOwners,x,y,resolve,Except.isOk,Except.toBool,Except.bind,Bind.bind,ty] at ok ⊢
  case transform t lang =>
    cases x : typeObject f t <;> cases y : resolveNamed f "pg_language" false [lang] <;>
      simp [fixedByOwners,x,y,resolve,Except.isOk,Except.toBool,Except.bind,Bind.bind,ty,named] at ok ⊢
  case largeObject n =>
    cases x : largeObjectOid n with
    | error => simp [resolve,x,bind,Except.bind]
    | ok id =>
      cases y : RenameContract.object? f.inventory "pg_largeobject" id with
      | none => simp [resolve,x,obj,y,names,bind,Except.bind]
      | some o =>
        simp [fixedByOwners,x,y] at ok
        simp [resolve,x,obj,y,auth,ok.2,bind,Except.bind]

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

/-- A reported dependency, including an explicit null when no extension
owns the object. The optional flag records the extra check on pinned OIDs. -/
structure Link where
  address : Address
  extension : Option Nat
  emptyPrivileges? : Option Bool := none
  deriving Repr, BEq, Inhabited

def Membership.link (m : Membership) : Link :=
  ⟨m.address,m.extension,if m.address.oid < 16384 then some (m.acl.isEmpty && m.initialAcl.isEmpty) else none⟩

def memberLink (s : State) (addr : Address) : Option Link :=
  (s.membership.find? (·.address == addr)).map Membership.link

/-- The extended membership path covers non-relation members. Relation extconfig,
per-column ACLs, and the extension's containing schema use ExtensionContract. -/
def membershipPermission (s : State) (addr : Address) (ext : Nat) (add : Bool)
    (observed : Option Link) : Result Unit := do
  inside (!["pg_class","pg_namespace"].contains addr.catalog && addr.subId == 0)
  let m ← known observed
  inside (m.address == addr)
  if addr.oid < 16384 then
    -- A pinned base type can acquire a pg_depend edge when its ACL is null.
    inside (addr.catalog == "pg_type" && superuser s && m.emptyPrivileges? == some true)
    let t ← known (RenameContract.object? s.inventory "pg_type" addr.oid)
    inside (t.kind == "b" && t.acl.isNone && ObjectOwnerContract.closed s.inventory.owners "pg_type" t.name)
  need (if add then m.extension.isNone else m.extension == some ext) "55000"

/-- A successful change uses the actual member's ACL. Old descriptions and
the ACLs of every other object are preserved. -/
def membershipPatch (s : State) (addr : Address) (ext : Nat) (add : Bool) : Output :=
  ⟨s.descriptions,s.membership.map fun row =>
    if row.address == addr then
      {row with
        extension := if add then some ext else none
        initialAcl := if add then row.acl else []}
    else row⟩

def changeMembership (s : State) (addr : Address) (ext : Nat) (add : Bool) : Result Output :=
  match membershipPermission s addr ext add (memberLink s addr) with
  | .error e => .error e
  | .ok _ => .ok (membershipPatch s addr ext add)

/-- The extension and its owner must be resolved before the member.
In particular, a malformed or missing member does not mask a missing
extension. This evaluator uses the same functions as the transition. -/
def evaluate (s : State) : CatalogObjectCommand → Result (Address × Output)
  | .comment t v =>
    match resolve s t with
    | .error e => .error e
    | .ok b =>
      if !b.authorized then .error (.sql "42501")
      else if v.all (fun value => !value.contains (Char.ofNat 0)) then
        .ok (b.address,storeComment s b.address v)
      else .error .outside
  | .extensionMember n add t =>
    match ObjectOwnerContract.lookup s.inventory.owners "pg_extension" false [n] (fun _ => true) with
    | none => if s.closedNames.contains ("pg_extension",n) then .error (.sql "42704") else .error .outside
    | some ext =>
      if !owns s ext then .error (.sql "42501") else
      match resolve s t with
      | .error e => .error e
      | .ok b =>
        if !b.authorized then .error (.sql "42501") else
        match changeMembership s b.address ext.oid add with
        | .error e => .error e
        | .ok out => .ok (b.address,out)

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

theorem Transition.evaluates {s : State} {cmd : CatalogObjectCommand} {addr : Address} {out : Output}
    (h : Transition s cmd addr out) : evaluate s cmd = .ok (addr,out) := by
  cases h with
  | comment found access text => simp [evaluate,found,access]; simpa using text
  | member ext owner found access update => simp [evaluate,ext,owner,found,access,update]

theorem noCertificate {s : State} {cmd : CatalogObjectCommand} {e : RenameContract.Issue}
    (failed : evaluate s cmd = .error e) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  have eq : s = cert.before := Option.some.inj cert.supplied
  rw [eq,cert.transition.evaluates] at failed
  contradiction

theorem not_certified_of_actionError (err : actionError cmd = some code) :
    ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err

private theorem resolved_nonarray_domain {s t b} (found : resolve s t = .ok b) :
    arrayDomain t = false := by
  cases t <;> try rfl
  case typeName dom ty =>
    cases bad : arrayDomain (.typeName dom ty) with
    | false => rfl
    | true =>
      cases lookup : typeObject s ty <;> simp [resolve,lookup,bad,need] at found <;> cases found

theorem Transition.targetAdmissible (valid : Transition s cmd addr after) :
    arrayDomain (target cmd) = false := by
  cases valid with
  | comment found _ _ | member _ _ found _ _ => exact resolved_nonarray_domain found

theorem excludesArrayDomain (bad : arrayDomain (target cmd) = true) :
    ¬ Nonempty (Certificate snapshot cmd) := by
  rintro ⟨cert⟩
  rw [cert.transition.targetAdmissible] at bad
  contradiction

/-- These comments resolve the parent table before its dependent object.
A domain constraint has a pg_type parent. -/
def commentParent? : ObjectReference → Option (List Name)
  | .constraint false path _ | .attached _ path _ => some path
  | _ => none

private theorem noParent {s : State} {path : List Name} {o : Object}
    (miss : ObjectOwnerContract.lookup s.inventory.owners "pg_class" true path (fun _ => true) = none) :
    resolveNamed s "pg_class" true path "42P01" ≠ .ok o := by
  intro resolved
  simp only [resolveNamed,Bind.bind,Except.bind] at resolved
  split at resolved
  · contradiction
  split at resolved
  · contradiction
  split at resolved
  · cases scope : ObjectOwnerContract.checkedScopes s.inventory.owners true path with
    | error => simp [RenameContract.ownerLookup,ObjectOwnerContract.closedObject,scope,Except.mapError,
          Bind.bind,Except.bind] at resolved
    | ok pair =>
      by_cases closed : ObjectOwnerContract.closed s.inventory.owners "pg_class" pair.2 <;>
        simp [RenameContract.ownerLookup,ObjectOwnerContract.closedObject,scope,closed,miss,Except.mapError,
          Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at resolved
  · simp [miss,throw,throwThe,MonadExceptOf.throw] at resolved
    repeat first | contradiction | split at resolved

theorem missingCommentParent {s : State} {path : List Name} {ref : ObjectReference}
    (parent : commentParent? ref = some path)
    (miss : ObjectOwnerContract.lookup s.inventory.owners "pg_class" true path (fun _ => true) = none) :
    ¬ Nonempty (Certificate (some s) (.comment ref v)) := by
  rintro ⟨cert⟩
  have step := cert.transition.evaluates
  rw [← Option.some.inj cert.supplied,evaluate] at step
  split at step
  · contradiction
  next found =>
    cases ref <;> simp [commentParent?] at parent
    case constraint dom path' n =>
      cases dom <;> simp at parent
      subst path'
      simp only [resolve,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind] at found
      split at found
      · contradiction
      next hit => exact noParent miss hit
    case attached _ path' _ =>
      subst path'
      simp only [resolve,Bind.bind,Except.bind] at found
      split at found
      · contradiction
      next hit => exact noParent miss hit

end SQLean.CatalogObjectContract
