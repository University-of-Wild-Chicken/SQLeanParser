import SQLean.CatalogStatementContract.WriteSpec
import SQLean.CatalogStatementContract.Rows

namespace SQLean.CatalogStatementContract.Writes
open Advanced SelectContract Rows

def gap := unsupported "catalog_write" "This write requires additional registered-type assignment or target resolution rules"

private def required {α : Type} (v : Option α) : Except Failure {x // v = some x} :=
  match v with | some x => .ok ⟨x,rfl⟩ | none => .error gap

def jointPred (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv)
    (scope : Scope) :
    (fuel : Nat) → (e : Option Advanced.Expr) → Except Failure {u // JointPredicate p s params scope e u}
  | 0,_ => .error exhausted
  | n+1,e => do
    match shape : e with
    | some (.binary op l r) =>
      if h : op = .and ∨ op = .or then
        let a ← jointPred p s params scope n (some l)
        let b ← jointPred p s params scope n (some r)
        return ⟨_, shape.symm ▸ JointPredicate.logical h a.property b.property⟩
      if let some _ := enumCompare s params scope op l r then
        let ⟨u, h⟩ ← required (enumCompare s params scope op l r)
        return ⟨u, shape.symm ▸ JointPredicate.comparison h⟩
    | some (.inList l values) =>
      match checked : enumList s params scope l values with
      | some u => return ⟨u, shape.symm ▸ JointPredicate.membership checked⟩
      | none => pure ()
    | some (.unary .not arg) =>
      let a ← jointPred p s params scope n (some arg)
      return ⟨_, shape.symm ▸ JointPredicate.negate a.property⟩
    | _ => pure ()
    let v ← checkPredicateCore NoSubqueries [] noSubqueryChecker n p params scope.scalar e
    return ⟨_, .ordinary v.property⟩

private def guards (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) :
    (fuel : Nat) → (bs : List (Advanced.Expr × Advanced.Expr)) → Except Failure {uses // Guards p s params scope bs uses}
  | _, [] => pure ⟨[],.nil⟩
  | 0, _::_ => .error exhausted
  | n+1, (cond,e)::rest => do
    let g ← jointPred p s params scope n (some cond)
    let r ← checkCompleteExpr n p params scope.scalar e
    let tail ← guards p s params scope n rest
    return ⟨_,.cons g.property r.valid tail.property⟩

private def enumArms (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) (t : NominalContract.Target) :
    (fuel : Nat) → (bs : List (Advanced.Expr × Advanced.Expr)) →
    Except Failure {v : Bool × List Parameter // EnumArms p s params scope t bs v.1 v.2}
  | _, [] => pure ⟨(false,[]),.nil⟩
  | 0, _::_ => .error exhausted
  | n+1, (cond,e)::rest => do
    let g ← jointPred p s params scope n (some cond)
    let ⟨(flag,uses),h⟩ ← required (enumAtom s params scope t e)
    let ⟨(more,tail),ht⟩ ← enumArms p s params scope t n rest
    return ⟨(flag || more,g.val ++ uses ++ tail),.cons g.property h ht⟩

def checkValue (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope)
    (fuel : Nat) (field : Field) (e : Advanced.Expr) : Except Failure {uses // Value p s params scope field e uses} := do
  match hf : field with
  | .ordinary c =>
    match shape : e with
    | .caseExpr none bs (some no) =>
      let g ← guards p s params scope fuel bs
      let fallback ← checkCompleteExpr fuel p params scope.scalar no
      let v ← checkCompleteExpr fuel p params scope.scalar (valueCase bs no)
      if assign : MutationContract.assignable (valueCase bs no) v.type c.type.base then
        return ⟨g.val ++ fallback.uses, by rw [hf,shape]; exact .ordinaryCase g.property fallback.valid v.valid v.collationValid assign⟩
      else throw gap
    | _ => pure ()
    let v ← checkCompleteExpr fuel p params scope.scalar e
    if h : MutationContract.assignable e v.type c.type.base then
      return ⟨_,hf.symm ▸ Value.ordinary v.valid v.collationValid h⟩
    else throw gap
  | .void .. => throw gap
  | .named c =>
    if target : enumTarget c.type then
      match h : e with
      | .caseExpr none bs (some no) =>
        if present : bs ≠ [] then
          let ⟨(ty,yu),hy⟩ ← enumArms p s params scope c.type fuel bs
          let ⟨(tn,nu),hn⟩ ← required (enumAtom s params scope c.type no)
          if ctx : ty || tn then return ⟨yu ++ nu, by rw [hf,h]; exact Value.enumCase target present hy hn ctx⟩
          else throw gap
        else throw gap
      | _ =>
        let ⟨(_,uses),ha⟩ ← required (enumAtom s params scope c.type e)
        return ⟨uses, hf.symm ▸ Value.enum target ha⟩
    else throw gap

def checkValues (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) :
    (fuel : Nat) → (fields : List Field) → (es : List Advanced.Expr) →
    Except Failure {uses // Values p s params scope fields es uses}
  | _, [], [] => pure ⟨[], .nil⟩
  | 0, _, _ => .error exhausted
  | n+1, c::cs, e::es => do
    let v ← checkValue p s params scope n c e
    let tail ← checkValues p s params scope n cs es
    return ⟨_, .cons v.property tail.property⟩
  | _, _, _ => .error gap

def checkTuples (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : Scope) (cols : List Field) :
    (fuel : Nat) → (rows : List (List Advanced.Expr)) → Except Failure {uses // Tuples p s params scope cols rows uses}
  | _, [] => pure ⟨[],.nil⟩
  | 0, _::_ => .error exhausted
  | n+1, es::rest => do
    let row ← checkValues p s params scope n cols es
    let tail ← checkTuples p s params scope cols n rest
    return ⟨_,.cons row.property tail.property⟩

end SQLean.CatalogStatementContract.Writes
