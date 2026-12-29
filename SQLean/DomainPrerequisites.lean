import SQLean.DefinitionPrerequisites
import SQLean.WrittenDomainContract.Spec
import SQLean.StoredPredicate

/-! Necessary conditions on stored domain declarations and standalone
composites. Catalog resolution may determine an earlier error than the
one that makes the declaration intrinsically impossible. -/
namespace SQLean.DomainPrerequisites
open Advanced
open WrittenDomainContract (Obstacle)
open TypeDefinitionContract (FieldType)
abbrev Input := DefinitionPrerequisites.Input
abbrev Types := TypeDefinitionContract.State

private theorem prior {α β : Type} {x : Option α} {k : α → Option β} {r : β}
    (ok : (x >>= k) = some r) : ∃ y, x = some y ∧ k y = some r := by
  cases x with
  | some y => exact ⟨y,rfl,ok⟩
  | none => cases ok

open TypeDefinitionContract in
theorem builtAttribute {s : Types} {field : Name × DataType} {a : Attribute}
    (ok : buildAttribute s field = some a) :
    a.name = field.1 ∧ s.builtinUsage.contains a.type.name = true := by
  obtain ⟨t,_,step⟩ := prior ok
  obtain ⟨_,allowed,done⟩ := prior step
  cases done
  simp [guard] at allowed
  exact ⟨rfl,by simpa using allowed.1⟩

open TypeDefinitionContract in
private theorem fieldNames {s : Types} {fs : List (Name × DataType)} {attrs : List Attribute}
    (ok : fs.mapM (buildAttribute s) = some attrs) :
    attrs.map (·.name) = fs.map Prod.fst := by
  induction fs generalizing attrs with
  | nil => simp at ok; subst attrs; rfl
  | cons f fs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,a,step⟩ := prior ok
    obtain ⟨_,rest,done⟩ := prior step
    cases done
    simp only [List.map_cons,(builtAttribute a).1,ih rest]

open TypeDefinitionContract in
theorem duplicate_excludes_creation {ns name} {fs : List (Name × DataType)}
    (duplicate : ¬ (fs.map Prod.fst).Nodup) (s after : Types) :
    ¬ Transition s ⟨ns,name,.createComposite fs⟩ after := by
  intro step
  cases step with
  | composite _ _ fields unique _ =>
    rw [fieldNames fields] at unique
    exact duplicate unique

def expression? : WrittenDomainEdit → Option Advanced.Expr
  | .setDefault e => some e
  | .add c => (WrittenDomainContract.clausePlan false c).input
  | .create _ [c] => (WrittenDomainContract.clausePlan true c).input
  | _ => none

structure Marker (cmd : WrittenDomain) where
  expr : Advanced.Expr
  written : expression? cmd.edit = some expr
  misplaced : StoredPredicate.Misplaced expr

def marker? (cmd : WrittenDomain) : Option (Marker cmd) := do
  match h : expression? cmd.edit with
  | none => none
  | some e =>
    let proof ← StoredPredicate.refute e
    return ⟨e,h,proof.down⟩

theorem Marker.excludesTyped {cmd : WrittenDomain} (m : Marker cmd) :
    ¬ SelectContract.ExprValidCore subqueries params env scope m.expr t uses :=
  m.misplaced.excludesExpression

inductive Phase where
  | opaque
  | error (state : String)
  | ready
  deriving BEq

private def temporary (name : Name) :=
  name == "pg_temp" || name.startsWith "pg_temp_" || name.startsWith "pg_toast_temp_"

private def addressed (i : Input) (p : List Name)
    (k : Option Name → Name → Phase) : Phase :=
  match p with
  | [name] => k none name
  | [ns,name] => if temporary ns then .opaque else k (some ns) name
  | [db,ns,name] => match i.database with
    | none => .opaque
    | some current =>
      if db != current then .error "0A000"
      else if temporary ns then .opaque else k (some ns) name
  | _ => .opaque

private def createPhase (s : Types) (ns : Option Name) (name : Name)
    (t : RoutineTargetType) : Phase := Id.run do
  let some schema := ns <|> s.creationSchema | return .error "3F000"
  if temporary schema then return .opaque
  unless s.schemas.contains schema do return .error "3F000"
  unless s.createSchemas.contains schema do return .error "42501"
  unless s.closedNames.contains name do return .opaque
  let id : TypeDefinitionContract.Id := ⟨schema,name⟩
  if s.otherTypes.contains id then return .opaque
  if (TypeDefinitionContract.allTypeIds s).contains id then return .error "42710"
  let .named raw := t | return .opaque
  unless raw.bounds.isEmpty && !raw.arrayKeyword && !raw.setOf do return .opaque
  let some base := TypeDefinitionContract.fieldType raw.base | return .opaque
  unless (TypeDefinitionContract.rank base).isSome do return .opaque
  if s.builtinUsage.contains base.name then return .ready else return .error "42501"

private def alterPhase (s : Types) (ns : Option Name) (name : Name) (cmd : WrittenDomain) : Phase := Id.run do
  if ns.any (fun n => !s.schemas.contains n) then return .error "3F000"
  if ns.any (fun n => !s.usableSchemas.contains n) then return .error "42501"
  unless s.closedNames.contains name do return .opaque
  let some id := TypeDefinitionContract.resolved s ns name | return .error "42704"
  if s.otherTypes.contains id then return .opaque
  let some old := s.domains.find? (·.id == id) | return .error "42809"
  unless TypeDefinitionContract.owns s old.owner do return .error "42501"
  if let .add c := cmd.edit then
    if (WrittenDomainContract.clausePlan false c).input.isSome then
      if let some label := WrittenDomainContract.namedCheck? c then
        if old.constraints.any (·.name == label) then return .error "42710"
  return .ready

def phase (i : Input) (cmd : WrittenDomain) : Phase :=
  addressed i cmd.path fun ns name =>
    match i.data,cmd.edit with
    | .types s,.create t _ => createPhase s ns name t
    | .types s,_ => alterPhase s ns name cmd
    | .tables s,.create .. =>
      let schema := ns.getD s.creationSchema
      if !s.namespaces.contains schema || temporary schema || s.createSchemas.contains schema then .opaque
      else .error "42501"
    | .tables s,_ =>
      if ns.any (fun n => !s.searchPath.contains n) then .opaque
      else if (ns.map List.singleton |>.getD s.searchPath).any (fun n => s.types.contains (n,name))
      then .opaque else .error "42704"
    | .unspecified,_ => .opaque

/-- Resolve a clause error only when no preceding cast can require
an unregistered type, type modifier or array descriptor. -/
private def simpleCast (t : DataType) : Except Unit Unit :=
  if (TypeDefinitionContract.fieldType t).isSome && t.modifiers.isEmpty then .ok () else .error ()

def firstClause (cmd : WrittenDomain) : Bool :=
  if cmd.edit matches .create _ (_ :: _ :: _) then false
  else (expression? cmd.edit).all fun e =>
    (DDLContract.firstInput simpleCast () 1024 e).isOk

inductive Verdict where
  | exactFailure (sqlstate : String)
  | impossible (issue : Obstacle)
  | duplicate
  | pending
  deriving BEq

def classify (i : Input) (cmd : WrittenDomain) : Verdict :=
  if let some c := ConstraintActions.domain cmd then .exactFailure c
  else
    let stop := WrittenDomainContract.obstruction cmd.edit
    match phase i cmd,stop with
    | .error code,_ => .exactFailure code
    | .ready,some why => if firstClause cmd then .exactFailure why.state else .impossible why
    | _,some why => .impossible why
    | _,none => .pending

inductive Derives (i : Input) : Advanced.Statement → Verdict → Prop where
  | domain : Derives i (.writtenDomain cmd) (classify i cmd)
  | duplicate {fields : List (Name × DataType)} (bad : ¬ (fields.map Prod.fst).Nodup) :
      Derives i (.typeDefinition ⟨ns,name,.createComposite fields⟩) .duplicate
  | pending : Derives i (.typeDefinition cmd) .pending

theorem Derives.domain_impossible {i cmd why} (cert : Derives i (.writtenDomain cmd) (.impossible why))
    (s : WrittenDomainContract.State) : ¬ ∃ after, WrittenDomainContract.Transition s cmd after := by
  have h : classify i cmd = .impossible why := by
    generalize same : Verdict.impossible why = v at cert
    cases cert
    rfl
  apply WrittenDomainContract.noSuccessor_of_obstruction (why := why)
  unfold classify at h
  split at h
  · cases h
  · cases hp : phase i cmd <;> cases obs : WrittenDomainContract.obstruction cmd.edit <;>
      simp [hp,obs] at h
    all_goals first | split at h <;> simp_all | simp_all

theorem Derives.duplicate_impossible {i cmd} (cert : Derives i (.typeDefinition cmd) .duplicate)
    (s after : Types) : ¬ TypeDefinitionContract.Transition s cmd after := by
  cases cert with
  | duplicate bad => exact duplicate_excludes_creation bad s after

def infer (i : Input) : (stmt : Advanced.Statement) → Option {v // Derives i stmt v}
  | .writtenDomain _ => some ⟨_,.domain⟩
  | .typeDefinition ⟨_,_,.createComposite fields⟩ =>
    if unique : (fields.map Prod.fst).Nodup then some ⟨_,.pending⟩
    else some ⟨_,.duplicate unique⟩
  | .typeDefinition _ => some ⟨_,.pending⟩
  | _ => none

end SQLean.DomainPrerequisites
