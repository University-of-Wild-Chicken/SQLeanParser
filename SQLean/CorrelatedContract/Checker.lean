import SQLean.CorrelatedContract.Spec
import SQLean.SelectContract.Checker
import SQLean.RenderContract.Admissibility

namespace SQLean.CorrelatedContract
open Advanced SelectContract

private def gap := unsupported "correlated_exists" "This correlated subquery needs a supported lexical binding, SELECT target and Boolean predicate"

private def rowCount? : (t : ExprType) → Option (PLift (RowCountCoercion t))
  | some ⟨.int32,n⟩ => some ⟨.int32Widen n⟩
  | some ⟨.smallInt,n⟩ => some ⟨.smallIntWiden n⟩
  | some ⟨.int64,n⟩ => some ⟨.int64Identity n⟩
  | some ⟨.numeric m,n⟩ => some ⟨.numericAssignment m n⟩
  | some ⟨.real,n⟩ => some ⟨.realAssignment n⟩
  | some ⟨.doublePrecision,n⟩ => some ⟨.doubleAssignment n⟩
  | _ => none

private def boundError (_cause : BoundRefuted params s outer e code) : Failure :=
  invalid ("postgresql." ++ code) "LIMIT and OFFSET require an integer row count independent of the current row"

private def checkBound (p : Profile) (params : SelectContract.ParameterEnv) (s : SelectContract.Scope)
    (outer : List SelectContract.Scope) (n : Nat) (e : Option Advanced.Expr) :
    Except Failure {uses // Bound p params s outer e uses} := do
  if shape : e.all independentBound then
    let count ← checkPagination n p params e
    return ⟨_,.closed shape count.property⟩
  match h : e with
  | none => throw gap
  | some arg =>
    match binding : localBound? s outer arg with
    | none => throw gap
    | some here =>
      let item ← checkCompleteExpr n p params (overlay (s :: outer)) arg
      if let some cast := rowCount? item.type then
        match owner : here with
        | true => throw (boundError (BoundRefuted.variable (owner ▸ binding) item.valid cast.down))
        | false => return ⟨_,h.symm ▸ Bound.enclosing (owner ▸ binding) item.valid item.collationValid cast.down⟩
      match base : item.type with
      | some t =>
        if absent : noCountCast t then
          throw (boundError (BoundRefuted.datatype binding (base ▸ item.valid) absent))
        throw gap
      | none => throw gap

mutual
  def checkCondition (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv)
      (scopes : List SelectContract.Scope) : (fuel : Nat) → (e : Option Advanced.Expr) →
      Except Failure {uses // Condition p tables params scopes e uses}
    | 0, _ => throw exhausted
    | n + 1, e => do
      match levels : scopes with
      | [s] =>
        match checkPredicateCore _ [] (checkExpressionSubquery (n+1) p tables params []) (n+1) p params s e with
        | .ok result => return ⟨_,levels.symm ▸ Condition.ordinary result.property⟩
        | .error err => if !e.any containsExists then throw err
      | _ => pure ()
      match eq : e with
      | none => return ⟨[],eq.symm ▸ Condition.absent⟩
      | some (.exists q) =>
        let body ← checkExists p tables params scopes n q
        return ⟨body.val,eq.symm ▸ Condition.existsQuery body.property⟩
      | some (.unary .not a) =>
        let arg ← checkCondition p tables params scopes n (some a)
        return ⟨arg.val,eq.symm ▸ Condition.neg arg.property⟩
      | some (.binary op a b) =>
        if h : op = .and ∨ op = .or then
          let lhs ← checkCondition p tables params scopes n (some a)
          let rhs ← checkCondition p tables params scopes n (some b)
          return ⟨_,eq.symm ▸ Condition.logic h lhs.property rhs.property⟩
      | _ => pure ()
      match eq : e with
      | some arg =>
        if safe : scopedScalar scopes arg = true then
          let scalar ← checkPredicateCore NoSubqueries [] noSubqueryChecker (n+1) p params (overlay scopes) (some arg)
          return ⟨scalar.val,by rw [eq]; exact Condition.scalar safe scalar.property⟩
        else throw gap
      | none => return ⟨[],eq.symm ▸ Condition.absent⟩

  def checkExists (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv)
      (outer : List SelectContract.Scope) : (fuel : Nat) → (q : Advanced.Query) →
      Except Failure {uses // ExistsBody p tables params outer q uses}
    | 0, _ => throw exhausted
    | n + 1, q => do
      match eq : q with
      | ⟨.select ⟨items,src,whereClause,[],none,false,[]⟩,[],false,[],limit,offset,[],_⟩ =>
        if localSource : localFrom src = true then
          let s ← checkSource (n+1) p tables params [] src
          if hi : items ≠ [] then
            if safe : projected s.scope outer items then
              let levels := s.scope :: outer
              let targets ← checkReturningIn (n+1) p tables params [] (overlay levels) items
              let pred ← checkCondition p tables params levels n whereClause
              -- PostgreSQL analyzes OFFSET first. Numbered and anonymous
              -- parameter occurrences still retain their written order.
              let off ← checkBound p params s.scope outer (n+1) offset
              let lim ← checkBound p params s.scope outer (n+1) limit
              return ⟨_,eq.symm ▸ ExistsBody.correlated localSource s.valid hi safe targets.valid
                pred.property off.property lim.property⟩
        throw gap
      | _ => throw gap
end

def checkTargets (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv)
    (s : SelectContract.Scope) (fuel : Nat) : (items : List Advanced.SelectItem) →
      Except Failure ((out : List OutputColumn) × {uses // Targets p tables params s items out uses})
  | [] => return ⟨[],[],.nil⟩
  | item :: rest => do
    let ⟨out,us,tail⟩ ← checkTargets p tables params s fuel rest
    match eq : item with
    | .expression e alias =>
      match shape : sublinkLabel e with
      | some label =>
        if validAlias : ∀ n ∈ alias, n ≠ "" then
          let test ← checkCondition p tables params [s] fuel (some e)
          have head := Targets.sublink shape validAlias test.property tail
          return ⟨⟨alias.getD label,⟨.bool,false⟩,none⟩ :: out,_,eq.symm ▸ head⟩
        else throw (invalid "empty_alias" "A projection alias must be nonempty")
      | none => pure ()
    | _ => pure ()
    let c ← checkReturningIn fuel p tables params [] s [item]
    return ⟨c.output ++ out,c.uses ++ us,.ordinary c.valid tail⟩

def check (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (fuel : Nat) : Except Failure (Certificate p tables params q) := do
  if fuel == 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ => gap)
  let ⟨env⟩ ← checkEnvironment p tables params
  match eq : q with
  | ⟨.select ⟨items,src,whereClause,[],none,false,[]⟩,[],false,[],none,none,[],_⟩ =>
    if hi : items ≠ [] then
      let s ← checkSource fuel p tables params [] src
      let ⟨out,itemUses,targets⟩ ← checkTargets p tables params s.scope fuel items
      let pred ← checkCondition p tables params [s.scope] fuel whereClause
      let uses := itemUses ++ s.uses ++ pred.val
      if order : ParameterOrder uses then
        return ⟨out,uses,eq.symm ▸ Derivation.select env.wellFormed env.supported env.collations s.valid hi targets pred.property,order⟩
      throw (invalid "parameter_notation" "Parameter occurrences must be consistently numbered or lexically consecutive anonymous slots")
    else throw gap
  | _ => throw gap

end SQLean.CorrelatedContract
