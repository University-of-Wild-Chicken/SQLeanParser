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

def edit (s : PrivilegeContract.State) (before : Registry) (cmd : PolicyDDL) :
    Except Error (PrivilegeContract.ObjectId × Registry) := do
  let some t := PrivilegeContract.resolve s .table ⟨cmd.table,cmd.schema,none⟩ | throw .lookup
  unless t.owner == s.currentUser do throw .owner
  let target := fun (r : Entry) => r.table == t.id && r.name == cmd.name
  let existing := before.find? target
  let initial ← match cmd.definition with
    | some (mode,k) =>
      if existing.isSome then throw .duplicate
      pure (Entry.mk t.id cmd.name mode k [none] none none)
    | none => match existing with | none => throw .absent | some r => pure r
  unless allowed initial.command cmd.usingExpr.isSome cmd.checkExpr.isSome do throw .options
  let roles ← match cmd.roles with
    | none => pure initial.roles
    | some ns => match bindRoles s [] ns with | some rs => pure rs | none => throw .badRole
  let output := {initial with
    roles := roles
    usingExpr := (cmd.usingExpr.map Condition.expression).orElse (fun _ => initial.usingExpr)
    checkExpr := (cmd.checkExpr.map Condition.expression).orElse (fun _ => initial.checkExpr)}
  return (t.id,if cmd.definition.isSome then before ++ [output] else before.map (fun r => if target r then output else r))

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

end SQLean.RowPolicyContract
