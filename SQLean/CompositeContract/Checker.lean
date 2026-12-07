import SQLean.CompositeContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.CompositeContract
open Advanced SelectContract

private def bounded := unsupported "composite.expression" "This composite expression requires a registered visible type, supported field inputs and a bound attribute"

def checkField (rs : Option Registry) (expr : Advanced.Expr) :
    Except Failure {t : ExactType // FieldValid rs expr t} := do
  match he : expr with
  | .fieldSelect (.cast (.literal (.text raw)) ⟨.named schema n,[]⟩) fieldName =>
    match hs : rs with
    | none => throw bounded
    | some catalog =>
      if hw : wellFormed catalog = true then
        match hb : resolve catalog schema n, hp : recordFields raw with
        | some entry, some values =>
          if ha : entry.fields.length = values.length then
            if hi : (entry.fields.zip values).all (fun (f,s) => f.kind.accepts s) = true then
              match h : (entry.fields.zip values).find? (fun pair => pair.1.name == fieldName) with
              | some (f,s) => return ⟨⟨f.kind.base,s.isEmpty⟩,he.symm ▸ FieldValid.literal hs hw hb hp ha hi h⟩
              | none => throw bounded
            else throw bounded
          else throw bounded
        | _, _ => throw bounded
      else throw bounded
  | _ => throw bounded

private def isField : Advanced.Expr → Bool
  | .fieldSelect .. => true | _ => false

private def operand (p : Profile) (tables : Catalog) (scope : SelectContract.Scope)
    (rs : Option Registry) (e : Advanced.Expr) (fuel : Nat) :
    Except Failure {t : ExactType // Operand p tables scope rs e t} := do
  if isField e then
    let field ← checkField rs e
    return ⟨_,.field field.property⟩
  let ordinary ← checkCompleteExprCore (QueryValid p tables []) [] (checkExpressionSubquery fuel p tables []) fuel p [] scope e
  match ht : ordinary.type, hu : ordinary.uses with
  | some t, [] => return ⟨t,.ordinary (ht ▸ hu ▸ ordinary.valid) (ht ▸ ordinary.collationValid)⟩
  | _, _ => throw bounded

def checkPredicate (p : Profile) (tables : Catalog) (scope : SelectContract.Scope) (rs : Option Registry)
    (e : Option Advanced.Expr) (fuel : Nat) : Except Failure (PLift (Predicate p tables scope rs e)) := do
  if fuel == 0 then throw exhausted
  match he : e with
  | some (.binary op a b) =>
    if isField a || isField b then
      let l ← operand p tables scope rs a (fuel - 1)
      let r ← operand p tables scope rs b (fuel - 1)
      if h : integerComparison op l.val r.val = true then return ⟨he.symm ▸ Predicate.compare l.property r.property h⟩
      else throw bounded
  | some (.isNull arg negated) =>
    if isField arg then
      let field ← checkField rs arg
      return ⟨he.symm ▸ Predicate.nullTest (negated := negated) field.property⟩
  | _ => pure ()
  let c ← checkPredicateCore (QueryValid p tables []) [] (checkExpressionSubquery fuel p tables []) fuel p [] scope e
  if h : c.val = [] then return ⟨.ordinary (h ▸ c.property)⟩
  else throw (invalid "policy.parameters" "A stored row security predicate cannot contain parameter slots")

end SQLean.CompositeContract
