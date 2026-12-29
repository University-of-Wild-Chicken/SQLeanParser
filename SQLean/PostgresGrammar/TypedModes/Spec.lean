import SQLean.TypeModifierContract.Spec
import SQLean.PostgresGrammar.TypedModes.Syntax
import SQLean.MutationContract.Spec
import SQLean.PLpgSQL.Spec

namespace SQLean.PostgresGrammar.TypedModes
open Advanced SelectContract

/-- Block-qualified declarations, positional parameters, and separately declared
composite fields preserve the distinction between nnames and indirection. -/
structure Variable where
  name : List Name
  position : Option Nat := none
  type : DataType
  writable : Bool := true
  fields : List (List Name × DataType) := []
  deriving Repr, BEq, Inhabited

/-- A defined user type and the generated array identified by pg_type.typarray. -/
structure TypeBinding where
  schema : Name
  name : Name
  kind : String
  oid : Nat
  arrayName : Name
  arrayOid : Nat
  deriving Repr, BEq, DecidableEq

structure Context where
  catalog : Option Advanced.Catalog := none
  variables : Option (List Variable) := none
  parameters : SelectContract.ParameterEnv := []
  typeCatalog : Option NominalContract.Snapshot := none
  initialTypes : Bool := false
  typeNamespaces : Option (List Name) := none
  typeBindings : List TypeBinding := []
  deriving Inhabited

inductive Denotation where
  | typeName (scalar : ScalarType) (setOf : Bool)
  | expression (columns : List OutputColumn)
  | assignment (declared : DataType) (effective : ScalarType)
  deriving Repr

/-- These scalar spellings come from GenericType in the raw PostgreSQL
grammar. In contrast, INTEGER and other SQL-standard heads name system
types directly. The AST keeps the scalar constructors for both classes. -/
def lookupSpelling? : TypeName → Option (Option Name × Name)
  | .named ns n => some (ns,n)
  | .text => some (none,"text") | .name => some (none,"name")
  | .date => some (none,"date") | .bytea => some (none,"bytea")
  | .json => some (none,"json") | .jsonb => some (none,"jsonb")
  | .uuid => some (none,"uuid")
  | _ => none

/-- A scalar shortcut must not bypass an earlier open namespace or shadow. -/
def stockVisible (snap : Option NominalContract.Snapshot) (t : TypeName) : Bool := Id.run do
  let some s := snap | return true
  let some (none,n) := lookupSpelling? t | return true
  for ns in s.searchPath do
    if ns == "pg_catalog" then return true
    let key : NominalContract.Identity := ⟨ns,n⟩
    if !s.closedNamespaces.contains ns || s.otherTypes.contains key || s.relations.contains key ||
        s.enums.any (·.id == key) then
      return false
  return false

def resolvedDeclaration (snap : Option NominalContract.Snapshot) :
    RoutineTargetType → TypeModifierContract.Result (DataType × Bool)
  | .named t => do
    unless stockVisible snap t.base.name do throw .outside
    if t.base.modifierValues.isEmpty then
      if NominalContract.requiresNominal snap t.base then throw .outside
      return (t.lookupType,t.setOf)
    if !(t.base.name matches .named ..) && DataTypeWellFormed t.base then return (t.lookupType,t.setOf)
    let head := match t.base.name with | .negativeScaleNumeric .. => TypeName.numeric | n => n
    let target := {t with base := ⟨head,[]⟩}
    return (← TypeModifierContract.declaration snap target (ConversionContract.modifierExprs t.base),t.setOf)
  | .modified t args [] => do
    unless stockVisible snap t.base.name do throw .outside
    return (← TypeModifierContract.declaration snap t args,t.setOf)
  | _ => throw .outside

def concreteDeclaration (t : RoutineTargetType) := (resolvedDeclaration none t).toOption

private def pathOf : Advanced.Expr → Option (List Name)
  | .column qualifier n ns => some (ns.toList ++ qualifier.toList ++ [n])
  | _ => none

private def offset (ps : SelectContract.ParameterEnv) := (ps.map (·.index)).foldl max 0

def bindings (ctx : Context) : SelectContract.ParameterEnv :=
  ctx.parameters ++ (ctx.variables.getD []).zipIdx.map (fun (v,i) =>
    ⟨offset ctx.parameters + i + 1,v.type,true⟩)

def leaf (ctx : Context) (vars : List Variable) : PLpgSQL.BindLeaf := fun e => do
  let candidates : List (Variable × Nat) := match e with
    | .parameter (.numbered n) => vars.zipIdx.filter (fun (v,_) => Variable.position v == some n)
    | _ => (pathOf e).map (fun path => vars.zipIdx.filter (fun (v,_) => Variable.name v == path)) |>.getD []
  match candidates with
  | [(_,i)] => return .parameter (.numbered (offset ctx.parameters + i + 1))
  | [] =>
    if let .parameter (.numbered n) := e then
      if ctx.parameters.any (·.index == n) then return e
    throw PLpgSQL.BindIssue.unsupported
  | _ => throw PLpgSQL.BindIssue.ambiguous

/-- With declared PL variables, bind source-free scalar targets. SQL column
resolution and PL name-conflict settings are required for combined namespaces. -/
def scopedQuery (ctx : Context) (q : Advanced.Query) : Option Advanced.Query := do
  let vs ← ctx.variables
  if vs.isEmpty then return q
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}})
  let items ← s.items.mapM fun i => match i with
    | .expression e a => do return .expression (← (PLpgSQL.bindExpr (leaf ctx vs) e).toOption) a
    | .all .. => none
  return {body := .select {items}}

private def fieldStep : RoutineNameStep → Option Name
  | .field name => some name
  | _ => none

structure Destination where
  binding : Variable
  declared : DataType
  subscripts : List Subscript
  deriving Repr, BEq, Inhabited

def destination (vars : List Variable) (m : AssignmentMode) (stmt : Assignment) : Option Destination := do
  guard (!vars.isEmpty)
  let additional := m.nameCount - 1
  guard (additional ≤ stmt.indirection.length)
  let names ← (stmt.indirection.take additional).mapM fieldStep
  let [v] := vars.filter (fun v => match stmt.target with
    | .variable n => v.name == n :: names
    | .parameter n => names.isEmpty && v.position == some n) | none
  let rest := stmt.indirection.drop additional
  let fields := rest.takeWhile (fun x => x matches .field _)
  let fieldNames ← fields.mapM fieldStep
  let type ← if fields.isEmpty then pure v.type else v.fields.lookup fieldNames
  let groups ← (rest.drop fields.length).mapM fun x => match x with
    | .subscripts indices => some indices
    | _ => none
  return ⟨v,type,groups.flatten⟩

inductive Valid (p : Profile) (ctx : Context) : {m : RawParseMode} → Fragment m → Denotation → Prop where
  | typeName (validRegistry : ∀ s ∈ ctx.typeCatalog, NominalContract.WellFormed s)
      (declaration : resolvedDeclaration ctx.typeCatalog t = .ok (d,setOf)) (wellFormed : DataTypeWellFormed d)
      (resolved : concreteType d = some scalar) : Valid p ctx (.typeName t) (.typeName scalar setOf)
  | expression (catalog : ctx.catalog = some c) (scope : scopedQuery ctx q = some bound)
      (typed : SelectValid p c (bindings ctx) bound out) : Valid p ctx (.expression q) (.expression out)
  | assignment (catalog : ctx.catalog = some c) (declarations : ctx.variables = some vars)
      (dest : destination vars mode command = some d) (writable : d.binding.writable = true)
      (scope : scopedQuery ctx command.value = some q) (typed : SelectValid p c (bindings ctx) q [col])
      (base : concreteType d.declared = some ty)
      (boundIndices : PLpgSQL.bindExprIndices (leaf ctx vars) d.subscripts = .ok bounds)
      (indices : MutationContract.ArrayWriteType p c (bindings ctx) [] .empty
        ⟨"target",⟨ty,true⟩,ty.defaultCollation⟩ bounds effective boundUses)
      (coerces : col.type.base = effective) :
      Valid p ctx (.assignment mode command) (.assignment d.declared effective)

private def writableTarget (ctx : Context) : {mode : RawParseMode} → Fragment mode → Bool
  | _,.assignment mode cmd => ((ctx.variables.bind (fun vs => destination vs mode cmd)).map (·.binding.writable)).getD false
  | _,_ => true

theorem valid_writable (v : Valid p ctx fragment out) : writableTarget ctx fragment = true := by
  cases v with
  | typeName => rfl
  | expression => rfl
  | assignment _ declarations dest writable _ _ _ _ _ _ => simp [writableTarget,declarations,dest,writable]

/-- A constant declaration rules out every possible assignment denotation. -/
theorem constant_has_no_assignment (varsOk : ctx.variables = some vars)
    (found : destination vars mode stmt = some d) (fixed : d.binding.writable = false) :
    ¬ ∃ out, Valid p ctx (.assignment mode stmt) out := by
  rintro ⟨_, proof⟩
  have valid := valid_writable proof
  simp [writableTarget,varsOk,found,fixed] at valid

/-- Some [] is a complete empty declaration list. Unlike an absent
environment, it rules out all target variables and positional parameters. -/
theorem empty_has_no_assignment (empty : ctx.variables = some []) :
    ¬ ∃ out, Valid p ctx (.assignment mode stmt) out := by
  rintro ⟨_,proof⟩
  have valid := valid_writable proof
  have dest : destination [] mode stmt = none := by
    rfl
  simp [writableTarget,empty,dest] at valid

structure Certificate (p : Profile) (ctx : Context) (v : Fragment m) where
  value : Denotation
  valid : Valid p ctx v value

end SQLean.PostgresGrammar.TypedModes
