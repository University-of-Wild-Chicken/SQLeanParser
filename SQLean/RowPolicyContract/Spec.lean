import SQLean.PrivilegeContract.Spec
import SQLean.CompositeContract.Spec

namespace SQLean.RowPolicyContract
open Advanced SelectContract

def profileName := "sqlean-pg16-row-policy-v0.1"

/-- Existing expressions are catalog definitions supplied by PostgreSQL.
Each replacement is the typed expression taken from the command. -/
inductive Condition where
  | stored (sql : String) | expression (expr : Advanced.Expr)
  deriving Repr, Inhabited

structure Entry where
  table : PrivilegeContract.ObjectId
  name : Name
  permissive : Bool
  command : PolicyCommand
  roles : List (Option Name)
  usingExpr : Option Condition
  checkExpr : Option Condition
  deriving Repr, Inhabited

abbrev Registry := List Entry

def allowed (c : PolicyCommand) (hasUsing hasCheck : Bool) : Bool :=
  !(c == .insert && hasUsing) && !([PolicyCommand.select,.delete].contains c && hasCheck)

def conditionOK : Condition → Bool
  | .stored t => !t.isEmpty && !t.toList.contains '\u0000'
  | .expression _ => true

def wellFormed (s : PrivilegeContract.State) (rs : Registry) : Bool :=
  PrivilegeContract.wellFormed s && (rs.map (fun r => (r.table,r.name))).Nodup &&
  rs.all fun r => r.table.kind == .table && s.objects.any (·.id == r.table) && PrivilegeContract.nameOK r.name &&
    !r.roles.isEmpty && (r.roles == [none] || r.roles.all (·.any s.roles.contains)) &&
    allowed r.command r.usingExpr.isSome r.checkExpr.isSome && r.usingExpr.all conditionOK && r.checkExpr.all conditionOK

private def bindRoles (s : PrivilegeContract.State) (doneRoles : List (Option Name)) :
    List SchemaRole → Option (List (Option Name))
  | [] => some doneRoles.reverse
  | role :: rest => do
    let r ← PrivilegeContract.grantee s role
    if r.isNone then return [none]
    bindRoles s (r :: doneRoles) rest

inductive Error where | duplicate | absent | badRole | options | lookup | owner
  deriving Repr, BEq, DecidableEq

/-- CREATE rejects contradictory clauses before consulting roles or tables.
ALTER needs the stored command and checks that restriction only after the
new predicates are transformed. -/
def compatibleOptions (cmd : PolicyDDL) : Bool :=
  cmd.definition.all fun defn => allowed defn.2 cmd.usingExpr.isSome cmd.checkExpr.isSome

/-- PostgreSQL binds the policy's role list before locking the relation.
An omitted list on ALTER means that the stored list survives. -/
def requestedRoles (s : PrivilegeContract.State) (cmd : PolicyDDL) :
    Except Error (Option (List (Option Name))) := do
  unless compatibleOptions cmd do throw .options
  match cmd.roles with
  | none => return none
  | some names =>
    let some roles := bindRoles s [] names | throw .badRole
    return some roles

def ownedTarget (s : PrivilegeContract.State) (cmd : PolicyDDL) :
    Except Error PrivilegeContract.ObjectId := do
  let some t := PrivilegeContract.resolve s .table ⟨cmd.table,cmd.schema,none⟩ | throw .lookup
  unless t.owner == s.currentUser do throw .owner
  return t.id

def prepare (s : PrivilegeContract.State) (cmd : PolicyDDL) :
    Except Error (PrivilegeContract.ObjectId × Option (List (Option Name))) := do
  let names ← requestedRoles s cmd
  let id ← ownedTarget s cmd
  return (id,names)

def finish (before : Registry) (cmd : PolicyDDL) (id : PrivilegeContract.ObjectId)
    (newRoles : Option (List (Option Name))) : Except Error Registry := do
  let target := fun (r : Entry) => r.table == id && r.name == cmd.name
  let existing := before.find? target
  let initial ← match cmd.definition with
    | some (mode,k) =>
      if existing.isSome then throw .duplicate
      pure (Entry.mk id cmd.name mode k [none] none none)
    | none => match existing with | none => throw .absent | some r => pure r
  unless allowed initial.command cmd.usingExpr.isSome cmd.checkExpr.isSome do throw .options
  let output := {initial with
    roles := newRoles.getD initial.roles
    usingExpr := (cmd.usingExpr.map Condition.expression).orElse (fun _ => initial.usingExpr)
    checkExpr := (cmd.checkExpr.map Condition.expression).orElse (fun _ => initial.checkExpr)}
  return if cmd.definition.isSome then before ++ [output] else before.map (fun r => if target r then output else r)

def edit (s : PrivilegeContract.State) (before : Registry) (cmd : PolicyDDL) :
    Except Error (PrivilegeContract.ObjectId × Registry) :=
  match prepare s cmd with
  | .error e => .error e
  | .ok (id,roles) =>
    match finish before cmd id roles with
    | .error e => .error e
    | .ok after => .ok (id,after)

theorem edit_preparation_error (h : prepare s cmd = .error e) (rs : Registry) :
    edit s rs cmd = .error e := by simp [edit, h]

theorem edit_prepared (h : prepare s cmd = .ok (objectId,roles))
    (done : finish rs cmd objectId roles = .ok after) :
    edit s rs cmd = .ok (objectId,after) := by simp [edit, h, done]

theorem edit_success_target (h : edit s rs cmd = .ok (objectId,after)) :
    ∃ roles, prepare s cmd = .ok (objectId,roles) := by
  unfold edit at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      exact ⟨_,by assumption⟩

structure Certificate (profile : Profile) (tables : Catalog) (state : Option PrivilegeContract.State)
    (policies : Option Registry) (cmd : PolicyDDL) (composites : Option CompositeContract.Registry := none) where
  ownership : PrivilegeContract.State
  before : Registry
  after : Registry
  target : PrivilegeContract.ObjectId
  scope : SelectContract.Scope
  supplied : state = some ownership ∧ policies = some before
  environment : WellFormedEnvironment tables [] ∧ SupportedEnvironment tables [] ∧ CollationEnvironment profile tables
  input : wellFormed ownership before = true
  transition : edit ownership before cmd = .ok (target,after)
  targetIdentity : (tables.filter (fun t => t.matchesReference cmd.table cmd.schema)).map
    (fun t => (t.schema.getD "public",t.name)) = [(target.schema.getD "public",target.name)]
  source : SourceValid profile tables [] [] (some (.table cmd.table none [] cmd.schema)) scope []
  usingValid : CompositeContract.Predicate profile tables scope composites cmd.usingExpr
  checkValid : CompositeContract.Predicate profile tables scope composites cmd.checkExpr
  output : wellFormed ownership after = true

theorem impossible_preparation (failed : prepare s cmd = .error error) :
    ¬ Nonempty (Certificate profile tables (some s) policies cmd composites) := by
  rintro ⟨c⟩
  have id := Option.some.inj c.supplied.1
  have before := c.transition
  rw [← id, edit_preparation_error failed] at before
  contradiction

end SQLean.RowPolicyContract
