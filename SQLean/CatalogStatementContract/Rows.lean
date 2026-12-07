import SQLean.CatalogStatementContract.RowSpec
import SQLean.SelectContract.Checker

namespace SQLean.CatalogStatementContract.Rows
open Advanced SelectContract

private def gap := unsupported "nominal_row_expression" "This projection, predicate or ordering needs additional catalog type rules"

def checkPredicate (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : RowScope) :
    (fuel : Nat) → (expr : Option Advanced.Expr) → Except Failure {uses // Predicate p s params scope expr uses}
  | 0, _ => .error exhausted
  | fuel+1, expr => do
    match h : expr with
    | some (.isNull e _) =>
      match bound : namedColumn scope e with
      | some _ => return ⟨[], h.symm ▸ Predicate.nullTest bound⟩
      | none => pure ()
    | some (.unary .not e) =>
      let c ← checkPredicate p s params scope fuel (some e)
      return ⟨c.val, h.symm ▸ Predicate.negate c.property⟩
    | some (.binary op l r) =>
      if boolean : op = .and ∨ op = .or then
        let a ← checkPredicate p s params scope fuel (some l)
        let b ← checkPredicate p s params scope fuel (some r)
        return ⟨a.val ++ b.val, h.symm ▸ Predicate.connect boolean a.property b.property⟩
      match bound : enumComparison s params scope op l r with
      | some uses => return ⟨uses, h.symm ▸ Predicate.compare bound⟩
      | none => pure ()
    | _ => pure ()
    match checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p params scope.scalar expr with
    | .ok c => return ⟨_, .scalar c.property⟩
    | .error (.inconclusive d) => throw (.inconclusive d)
    | .error _ => throw gap

private def required {α : Type} (input : Option α) : Except Failure {v // input = some v} :=
  match input with | some v => .ok ⟨v,rfl⟩ | none => .error gap

private def single {α : Type} (xs : List α) : Except Failure {v // xs = [v]} :=
  match xs with | [v] => .ok ⟨v,rfl⟩ | _ => .error gap

def check (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Except Failure (Certificate p s cat params q) := do
  if fuel = 0 then throw exhausted
  if env : WellFormedEnvironment cat params ∧ Declared s cat params ∧ CollationEnvironment p cat then
    let ⟨f,hform⟩ ← required (form? q)
    let ⟨t,ht⟩ ← single (cat.filter (fun t => t.matchesReference f.name f.schema))
    let ⟨fields,hf⟩ ← required (t.columns.mapM (field s t))
    let scope : RowScope := ⟨t, f.alias, fields⟩
    let ⟨parts,hp⟩ ← required (f.items.mapM (project scope))
    let clauses ← if ok : clausesOK scope f parts.flatten q.orderBy then pure (PLift.up ok) else throw gap
    let pred ← checkPredicate p s params scope fuel f.predicate
    if sort : q.orderBy.all (fun term => (sortField scope parts.flatten term).any Field.comparable) then
      let bounds ← checkPaginationBounds p params q fuel
      if order : ParameterOrder (pred.val ++ if q.offsetFirst then bounds.offsetUses ++ bounds.limitUses else bounds.limitUses ++ bounds.offsetUses) then
        return ⟨parts.flatten, env.1, env.2.1, env.2.2, f, t, fields, parts, pred.val, bounds.limitUses, bounds.offsetUses,
          hform, ht, hf, hp, rfl, clauses.down, pred.property, sort, bounds.valid, order⟩
      else throw (invalid "parameter_notation" "Use consistent parameter notation in lexical order")
    else throw gap
  else throw (unsupported "catalog_declarations" "The table, collation and type declarations must describe a supported catalog")

end SQLean.CatalogStatementContract.Rows
