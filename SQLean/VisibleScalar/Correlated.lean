import SQLean.VisibleScalar.DerivedArgument

/-! System-column references inside EXISTS. Lookup visits inner namespaces
first. Finding a qualifier commits to its relation, even if that relation
does not supply the requested attribute. An unqualified name instead looks
for a column at each level. -/
namespace SQLean.VisibleScalar.Join
open Advanced SelectContract Composition

namespace Correlated

structure Namespace where
  scope : SelectContract.Scope
  bare : Option (List Name)
  inFilter : Bool
  duplicates : List Name

def taskNamespace (scope : SelectContract.Scope) (task : Task) : Namespace :=
  ⟨scope,task.bare,task.slot.inFilter,task.duplicates⟩

def localNamespace (scope : SelectContract.Scope) (src : Option Advanced.From) : Namespace :=
  ⟨scope,match src with
    | none => some []
    | some f => SystemAttributeContract.exposed f,true,
    ((src.bind (source? 1)).map (·.duplicates)).getD []⟩

inductive Origin where
  | physical
  | ordinary (key : Name) (oid : Nat) (collation : Option CollationId) (nullable : Bool)
  | record
  | notation (key : Name)
  deriving BEq, DecidableEq

structure Owner where
  scope : SelectContract.Scope
  alias : Name
  depth : Nat
  inFilter : Bool
  origin : Origin

inductive Step where
  | outward
  | here (alias : Name) (origin : Origin)
  | failed (code : String)

/-- Only a proved absence at this level licenses an outward step. An
ordinary field of a derived table is never a physical system attribute. -/
def step? (s : Snapshot) (ns : Namespace) (arg : E) : Option Step := do
  let .column qualifier key none := arg | none
  guard (TableNamespace.idOK key)
  if let some name := qualifier then
    guard (TableNamespace.idOK name)
    match ns.scope.matchingRelations name with
    | [] => return .outward
    | [rel] =>
      match rel.origin with
      | .base _ =>
        let _ ← SystemAttributeContract.attribute? key
        return .here name .physical
      | .derived =>
        match rel.columns.filter (·.name == key) with
        | [col] => return .here name (.ordinary key (← systemScalarOid? col.type.base) col.collation col.type.nullable)
        | [] =>
          let localScope := {ns.scope with relations := [rel], output := rel.columns}
          if let some code := columnFailure? s localScope arg then return .failed code
          -- The qualifier matched. Try field notation on this row only.
          guard (s.allNames.contains key)
          return .here name (.notation key)
        | _ => return .failed "42702"
      | _ => none
    | _ => none
  else
    -- PostgreSQL looks for a column at *every* level before considering
    -- a whole-row name. Retain the columns and postpone alias fallback.
    let columns := {ns.scope with relations := []}
    match ← SystemAttributeContract.lookup? columns (← ns.bare) key with
    | .missing => return .outward
    | .table alias => return .here alias .physical
    | .ambiguous => return .failed "42702"
    | .ordinary col =>
      let [rel] := ns.scope.relations.filter (fun r => r.visible && r.columns.any (·.name == key))
        | none
      guard (rel.origin == .derived)
      return .here rel.name (.ordinary key (← systemScalarOid? col.type.base) col.collation col.type.nullable)

def absent? : E → Option String
  | .column (some _) _ none => some "42P01"
  | .column none _ none => some "42703"
  | _ => none

/-- A whole-row name is a fallback only after column lookup has failed
at every level. The innermost matching relation then takes precedence.
An empty result of the outer Option leaves the lookup undecided. -/
def rowChoice? (ns : Namespace) (arg : E) (next : Answer Owner) : Option (Option Name) := do
  let .column none key none := arg | return none
  unless next matches .error "42703" | .ok {origin := .record, ..} do return none
  match ns.scope.matchingRelations key with
  | [] => return none
  | [rel] =>
    guard (rel.origin == .derived)
    return some key
  | _ => none

def prefer (ns : Namespace) (d : Nat) (next : Answer Owner) : Option Name → Answer Owner
  | none => next
  | some name => .ok ⟨ns.scope,name,d,ns.inFilter,.record⟩

inductive Resolves (s : Snapshot) (arg : E) :
    List Namespace → Nat → Answer Owner → Prop where
  | absent (failure : absent? arg = some code) :
      Resolves s arg [] d (.error code)
  | failed (step : step? s ns arg = some (.failed code)) :
      Resolves s arg (ns :: rest) d (.error code)
  | here (step : step? s ns arg = some (.here name origin)) :
      Resolves s arg (ns :: rest) d (.ok ⟨ns.scope,name,d,ns.inFilter,origin⟩)
  | outward (step : step? s ns arg = some .outward)
      (next : Resolves s arg rest (d + 1) result)
      (choice : rowChoice? ns arg result = some row) :
      Resolves s arg (ns :: rest) d (prefer ns d result row)

theorem Resolves.unique (left : Resolves s arg scopes d a)
    (right : Resolves s arg scopes d b) : a = b := by
  induction left generalizing b with
  | absent h => cases right <;> simp_all
  | failed h => cases right <;> simp_all
  | here h => cases right <;> simp_all
  | outward h _ choice ih =>
    cases right with
    | outward _ other chosen =>
      have eq := ih other
      cases eq
      have eq' := Option.some.inj (choice.symm.trans chosen)
      cases eq'
      rfl
    | _ => simp_all

theorem Resolves.depth_bound (found : Resolves s arg scopes d (.ok owner)) :
    d ≤ owner.depth ∧ owner.depth < d + scopes.length := by
  generalize eq : (Except.ok owner : Answer Owner) = result at found
  induction found with
  | absent | failed => contradiction
  | here => cases eq; simp
  | @outward ns rest d result row _ _ _ ih =>
    cases row with
    | none =>
      have := ih eq
      simp only [List.length_cons]
      omega
    | some _ => simp [prefer] at eq; subst owner; simp

/-- An aggregate argument is checked under the restrictions of the
query it refers to. The recorded scope and clause both come from the
namespace at the reported depth, including for a whole-row fallback. -/
theorem Resolves.owner_namespace (found : Resolves s arg scopes d (.ok owner)) :
    ∃ ns, scopes[owner.depth - d]? = some ns ∧
      owner.scope = ns.scope ∧ owner.inFilter = ns.inFilter := by
  generalize eq : (Except.ok owner : Answer Owner) = result at found
  induction found with
  | absent | failed => contradiction
  | here => cases eq; simp
  | @outward ns rest d result row _ next _ ih =>
    cases row with
    | none =>
      change Except.ok owner = result at eq
      subst result
      have lower := next.depth_bound
      have index : owner.depth - d = owner.depth - (d + 1) + 1 := by omega
      rw [index, List.getElem?_cons_succ]
      exact ih rfl
    | some _ => simp [prefer] at eq; subst owner; simp

def resolve? (s : Snapshot) (arg : E) : (scopes : List Namespace) → (d : Nat) →
    Option {res : Answer Owner // Resolves s arg scopes d res}
  | [],_ => match h : absent? arg with
    | none => none
    | some _ => some ⟨_,.absent h⟩
  | ns :: rest,d => do
    match h : step? s ns arg with
    | none => none
    | some (.failed _) => return ⟨_,.failed h⟩
    | some (.here _ _) => return ⟨_,.here h⟩
    | some .outward =>
      let ⟨result,proof⟩ ← resolve? s arg rest (d+1)
      match choice : rowChoice? ns arg result with
      | none => none
      | some _ => return ⟨_,.outward h proof choice⟩

/-- The original call, with only its physical argument disambiguated. -/
def qualify? (expr : E) (alias : Name) : Option E := do
  let some (.column _ key none) := systemArgument expr | none
  let arg := Advanced.Expr.column (some alias) key none
  match expr with
  | .call path [_] => return .call path [arg]
  | .cast (.call path [_]) ty => return .cast (.call path [arg]) ty
  | .aggregate .count _ false => return .aggregate .count arg false
  | .cast (.aggregate .count _ false) ty => return .cast (.aggregate .count arg false) ty
  | _ => none

def predicateError : Answer OutputColumn → Option String
  | .error code => some code
  | .ok c => if c.type.base == .bool then none else some "42804"


structure Evaluation (s : Snapshot) where
  calls : Calls s
  outcome : Answer OutputColumn

/-- A whole-row call is considered only after the column search. In
field notation the callee receives the relation itself, even if an
ordinary column shares the relation's name. The outer routine then
receives the inner result, rather than the record. -/
def derived? (s : Snapshot) (owner : Owner) (expr : E) : Option (Evaluation s) := do
  let ref ← SystemCall.access? expr
  let arg := fun k oid => Argument.Input.mk owner.alias owner.depth k oid none
  let (input,earlier) ← match owner.origin with
    | .ordinary key oid coll _ => pure ({arg (.column key) oid with collation := coll},[])
    | .record => pure (arg .record 2249,[])
    | .notation key => do
      let field ← Argument.bind? s ⟨key,none,ref.arg,false⟩ (arg .record 2249)
      let some fact := field.selected | none
      guard (!fact.aggregate && fact.stock.isNone)
      let .ok out ← field.outcome owner.inFilter | none
      pure ({arg .result fact.result with collation := out.collation},[CallSite.argument field])
    | .physical => none
  let b ← Argument.bind? s ref input
  return ⟨earlier ++ [.argument b],← b.outcome owner.inFilter⟩

/-- COUNT is non-null even on empty input. For an ordinary argument
PG_TYPEOF knows the declared type even if the value is null. ABS uses
the input nullability only for a strict stock overload. -/
def projected (origin : Origin) (calls : Calls s) (col : OutputColumn) : Composition.Value :=
  let agg := calls.any CallSite.aggregate
  let nonNull := agg || (match origin, calls.getLast? with
    | .ordinary _ _ _ nullable, some (.argument b) =>
      b.selected.any fun f => f.stock == some 1619 ||
        (f.stock.isSome && b.ref.name == "abs" && !nullable)
    | _, _ => false)
  let column := {col with type := {col.type with nullable := !nonNull}}
  ⟨aggregateValue column,some column.type,!agg⟩

/-- Projection and predicate calls use the same single-level lookup
as correlated predicates. Successful aggregates bind their arguments
before the grouping check on the entire SELECT. -/
def notation? (s : Snapshot) (scope : SelectContract.Scope) (task : Task) :
    Option (Calls s × Answer Composition.Value) := do
  let arg ← systemArgument task.slot.expr
  let ⟨.ok owner,_⟩ ← resolve? s arg [taskNamespace scope task] 0 | none
  let v ← derived? s owner task.slot.expr
  match v.outcome with
  | .error code => return (v.calls,.error code)
  | .ok col =>
    if task.slot.role == .predicate && col.type.base != .bool then return (v.calls,.error "42804")
    return (v.calls,.ok (projected owner.origin v.calls col))

/-- COUNT has a single argument and returns bigint. Its syntactic
location can be a deeper WHERE than the query evaluating the aggregate.
In this fragment a legal COUNT still fails the boolean predicate test,
so a successful judgment never introduces a new grouped output. -/
def supported {s scope} (b : SystemCall.Binding s scope) :=
  !b.aggregate || b.selected.any (fun f => f.oid == 2147 && f.result == 20)

/-- Every existential owns a source derivation. Only the innermost
predicate performs overload selection. A failed column lookup precedes
the routine check, and a nonboolean result fails in WHERE. -/
inductive Predicate (s : Snapshot) (catalog : Catalog) :
    List Namespace → E → Option String → Calls s → Prop where
  | layer (form : existsLayer? e = some (src,pred))
      (source : SourceValid .basicV37 catalog [] [] src scope [])
      (inner : Predicate s catalog (localNamespace scope src :: scopes) pred reasonCode calls) :
      Predicate s catalog scopes e reasonCode calls
  | name (argument : systemArgument e = some arg)
      (lookup : Resolves s arg scopes 0 (.error code)) :
      Predicate s catalog scopes e (some (diagnostic (scopes.flatMap (·.duplicates)) arg code)) []
  | call {owner : Owner} (argument : systemArgument e = some arg)
      (lookup : Resolves s arg scopes 0 (.ok owner))
      (physical : owner.origin = .physical)
      (binding : SystemCall.Binding s owner.scope)
      (applied : qualify? e owner.alias = some binding.term)
      (allowed : supported binding)
      (checked : binding.outcome owner.inFilter = some result) :
      Predicate s catalog scopes e (predicateError result) [.system owner.scope binding (some owner.depth)]
  | derived {owner : Owner} {value : Evaluation s} (argument : systemArgument e = some arg)
      (lookup : Resolves s arg scopes 0 (.ok owner))
      (applied : derived? s owner e = some value) :
      Predicate s catalog scopes e (predicateError value.outcome) value.calls

structure Checked (s : Snapshot) (catalog : Catalog) (scopes : List Namespace) (expr : E) where
  failure : Option String
  calls : Calls s
  valid : Predicate s catalog scopes expr failure calls

def check? (s : Snapshot) (catalog : Catalog) :
    Nat → (scopes : List Namespace) → (e : E) → Option (Checked s catalog scopes e)
  | 0,_,_ => none
  | fuel+1,scopes,e => do
    match layer : existsLayer? e with
    | some (src,pred) =>
      let localSource ← (checkSource 1024 .basicV37 catalog [] [] src).toOption
      if empty : localSource.uses = [] then
        let v ← check? s catalog fuel (localNamespace localSource.scope src :: scopes) pred
        return ⟨_,_,.layer layer (empty ▸ localSource.valid) v.valid⟩
      else none
    | none =>
      match argument : systemArgument e with
      | none => none
      | some arg =>
        let ⟨result,lookup⟩ ← resolve? s arg scopes 0
        match result,lookup with
        | .error _,proof => return ⟨_,_,.name argument proof⟩
        | .ok owner,proof =>
          if physical : owner.origin = .physical then
            match applied : qualify? e owner.alias with
            | none => none
            | some term =>
              let b ← SystemCall.bind? s owner.scope term
              if ok : term = b.term ∧ supported b then
                match checked : b.outcome owner.inFilter with
                | none => none
                | some _ =>
                  return ⟨_,_,.call argument proof physical b (applied.trans (congrArg some ok.1)) ok.2 checked⟩
              else none
          else
            match applied : derived? s owner e with
            | none => none
            | some _ => return ⟨_,_,.derived argument proof applied⟩

/-- A local reference inside EXISTS does not read an ungrouped row
of the enclosing SELECT. A reference crossing every layer does. -/
def freeAt (calls : Calls s) : Nat → Nat → E → Bool
  | 0,_,_ => true
  | fuel+1,depth,e =>
    match existsLayer? e with
    | some (_,pred) => freeAt calls fuel (depth + 1) pred
    | none => calls.any fun
      | .system _ _ d => d == some depth
      | .argument b => b.arg.depth == depth

/-- EXISTS and NOT EXISTS can never return NULL. -/
def value (e : E) (calls : Calls s) : Composition.Value :=
  ⟨.unary .not (.literal (.bool false)), some ⟨.bool,false⟩,freeAt calls 256 0 e⟩

end Correlated
end SQLean.VisibleScalar.Join
