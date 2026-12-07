import SQLean.ZippedProjection.Spec
import SQLean.CatalogStatementContract.WriteSpec

namespace SQLean.IndexInferenceContract
open Advanced SelectContract CatalogStatementContract.Rows
abbrev IdName := NominalContract.Identity

/-- Exact scalar pg_proc signature. The two uniqueness flags count all candidate
names, including overloaded, variadic and default-argument competitors. -/
structure FunctionEntry where
  oid : Nat
  id : IdName
  inputs : List IdName
  soleQualified : Bool
  soleVisible : Bool
  deriving Repr, BEq, Inhabited

/-- No functionOid denotes the single-column IS NOT NULL atom. Function atoms
use the pg_proc identity stored in the index expression's FuncExpr. -/
structure Atom where
  functionOid : Option Nat
  columns : List Name
  deriving Repr, BEq, Inhabited
structure IndexEntry where
  name : Name
  table : IdName
  keys : List Name
  predicate : Option (List Atom)
  immediate : Bool
  deriving Repr, BEq, Inhabited
structure State where
  functions : List FunctionEntry
  indexes : List IndexEntry
  builtinNamespace : Bool
  deriving Repr, BEq, Inhabited

def typeId : Field → Option IdName
  | .ordinary c => do
    guard (!c.type.base.isArray)
    if let .catalogAtom a := c.type.base then return ⟨"pg_catalog",a.name⟩
    return ⟨"pg_catalog",typeNameLabel c.type.base.dataType.name⟩
  | .named c => if !c.type.array then some c.type.base.identity else none
  | .void .. => none

/-- The snapshot contains only executable, immutable, non-set-returning,
nonvariadic pg_proc functions returning boolean, without default arguments. -/
def booleanFunction (state : State) (lookup : Advanced.Expr → Option Field) (expr : Advanced.Expr) : Option Nat := do
  let .call path args := expr | none
  let input ← args.mapM (fun arg => (lookup arg).bind typeId)
  let [fn] := state.functions.filter (fun f => f.oid > 0 && f.inputs == input &&
    ((f.soleVisible && path == [f.id.name]) || (f.soleQualified && path == [f.id.schema, f.id.name]))) | none
  return fn.oid

def bound (scope : RowScope) : Advanced.Expr → Option Field
  | .column qualifier name schema => scope.lookup qualifier name schema
  | _ => none

def atoms (state : State) (scope : RowScope) : Advanced.Expr → Option (List Atom)
  | .binary .and l r => do return (← atoms state scope l) ++ (← atoms state scope r)
  | .isNull e true => do return [⟨none, [(← bound scope e).name]⟩]
  | e => do
    let oid ← booleanFunction state (bound scope) e
    let .call _ args := e | none
    let names ← args.mapM (fun arg => (bound scope arg).map Field.name)
    return [⟨some oid,names⟩]

/-- A conjunction implies the stored index predicate if it contains every
stored atom. Equivalence is deliberately tested on bound function OIDs and
ordered attribute identities. Other PostgreSQL implication reasoning is open. -/
def infers (state : State) (table : CatalogTable) (scope : RowScope) (names : List Name) (whereExpr : Advanced.Expr) : Bool := Id.run do
  let some ns := table.schema | return false
  let some conditions := atoms state scope whereExpr | return false
  let arbiters := state.indexes.filter (fun i => i.table == ⟨ns,table.name⟩ &&
    names.all i.keys.contains && i.keys.all names.contains)
  return state.builtinNamespace && !names.isEmpty && decide names.Nodup && names.all (fun n => (scope.lookup none n none).isSome) &&
    arbiters.all (·.immediate) && arbiters.any (fun i => i.predicate.any (fun pred => pred.all conditions.contains))

def accepts (source target : Field) : Bool := match source, target with
  | .ordinary c,.ordinary t => implicitCast c.type.base t.type.base
  | .named c,.named t => c.type == t.type
  | _,_ => false

inductive Body (p : Profile) (s : NominalContract.Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : State) :
    Advanced.Statement → List Parameter → Prop where
  | insert (relation : cat.filter (fun tab => tab.matchesReference name schema) = [tab])
      (resolved : tab.columns.mapM (field s tab) = some fields)
      (query : ZippedProjection.Valid p s ps q output uses)
      (targets : CatalogStatementContract.Writes.targets fields cols output.length = some written)
      (assignments : output.length = written.length ∧ (output.zip written).all (fun (a,b) => accepts a b))
      (arbiter : infers state tab ⟨tab,alias,fields⟩ indexes pred) :
      Body p s cat ps state (.insert ⟨name,alias,cols,.query q,some ⟨some (.columns indexes),.nothing,some pred⟩,[],schema,none⟩) uses

structure Certificate (p : Profile) (s : NominalContract.Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (state : State) (cmd : Advanced.Statement) where
  uses : List Parameter
  environment : WellFormedEnvironment cat ps
  declarations : CatalogStatementContract.Declared s cat ps
  collations : CollationEnvironment p cat
  analysis : Body p s cat ps state cmd uses
  order : ParameterOrder uses
end SQLean.IndexInferenceContract
