import SQLean.SystemAttributeContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.SystemAttributeContract
open Advanced SelectContract

private structure Projected (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem) where
  output : List Field
  uses : List Parameter
  valid : Projection p cat params scope items output uses

private def project? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem) : Option (Projected p cat params scope items) :=
  match items with
  | [] => some ⟨[],[],.nil⟩
  | item :: rest => do
    match bound : resolve? scope item with
    | some col =>
      let tail ← project? fuel p cat params scope rest
      return ⟨col :: tail.output,tail.uses,.system bound tail.valid⟩
    | none =>
      let head ← (checkReturningItems fuel p cat params scope [item]).toOption
      let tail ← project? fuel p cat params scope rest
      return ⟨(head.output.map Field.regular ++ tail.output),head.uses ++ tail.uses,.regular head.valid tail.valid⟩

structure Certificate (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) where
  outcome : Outcome
  uses : List Parameter
  evidence : Judgment p cat params q outcome uses

def Certificate.output (cert : Certificate p cat params q) : Option (List Field) :=
  match cert.outcome with
  | .typed fields => some fields
  | .single col => some [col]
  | _ => none

private structure Denial (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (expr : Advanced.Expr) where
  uses : List Parameter
  state : String
  failed : PredicateFailure p cat params scope expr uses state

private def denial? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (expr : Advanced.Expr) : Option (Denial p cat params scope expr) := do
  match matched : expr with
  | .parameter (.numbered n) =>
    if absent : params.any (·.index == n) = false then
      if bounded : 0 < n ∧ n ≤ 2147483647 then
        return ⟨[.numbered n],"42P02",by rw [matched]; exact .parameter bounded.1 bounded.2 absent⟩
  | _ => pure ()
  let v ← (checkCompleteExprCore (QueryValid p cat params) [] (checkExpressionSubquery fuel p cat params)
    fuel p params scope expr).toOption
  match failure : booleanOperand (functionStringLiteral expr) v.type with
  | .refused code => return ⟨v.uses,code,.conversion v.valid v.collationValid failure⟩
  | _ => none

def check? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Option (Certificate p cat params q) := do
  let ⟨env⟩ ← (checkEnvironment p cat params).toOption
  if real : ordinary cat then
    match plain : plain? q with
    | none => none
    | some s =>
      let src ← (checkSource fuel p cat params [] (sourceWithAlias s.source)).toOption
      if bounded : namesBounded src.scope then
        let ctx : Context p cat params q s src.scope src.uses :=
          ⟨env.wellFormed,env.collations,env.supported,real,plain,src.valid,bounded⟩
        match blocked : first? s src.scope with
        | some .missing => return ⟨.hidden,src.uses,.missing ctx blocked⟩
        | some .ambiguous => return ⟨.ambiguous,src.uses,.ambiguous ctx blocked⟩
        | _ => pure ()
        match bound : single? s src.scope with
        | some col =>
          if ordered : ParameterOrder src.uses then
            return ⟨.single col,src.uses,.single ctx bound ordered⟩
        | none => pure ()
        let cols ← project? fuel p cat params src.scope s.items
        if focus : cols.output.any physical then
          if width : cols.output.length ≤ 1664 then
            match checkPredicateCore (QueryValid p cat params) []
                (checkExpressionSubquery fuel p cat params) fuel p params src.scope s.whereClause with
            | .ok pred =>
              if ordered : ParameterOrder (cols.uses ++ src.uses ++ pred.val) then
                return ⟨.typed cols.output,_,.valid ctx cols.valid focus width pred.property ordered⟩
              else none
            | .error (.invalid _) =>
              match clause : s.whereClause with
              | none => none
              | some expr =>
                let denied ← denial? fuel p cat params src.scope expr
                if ordered : ParameterOrder (cols.uses ++ src.uses ++ denied.uses) then
                  return ⟨.predicate denied.state,_,.predicate ctx cols.valid focus width clause denied.failed ordered⟩
                else none
            | _ => none
          else none
        else none
      else none
  else none

theorem check_sound (accepted : (check? fuel p cat params q).isSome) :
    Judgment p cat params q ((check? fuel p cat params q).get accepted).outcome
      ((check? fuel p cat params q).get accepted).uses :=
  ((check? fuel p cat params q).get accepted).evidence

structure FunctionCertificate (p : Profile) (cat : Catalog) (r : Routine) where
  error : Option String
  evidence : SQLBody p cat r error

def functionBody? (fuel : Nat) (p : Profile) (cat : Catalog) (r : Routine) :
    Option (FunctionCertificate p cat r) := do
  match form : function? cat r with
  | some (q,t) =>
    let checked ← check? fuel p cat (RoutineContract.parameters r) q
    if numbered : RoutineContract.nativeUses checked.uses then
      match h : checked.outcome with
      | .predicate state => return ⟨some state,.predicate form (h ▸ checked.evidence) numbered⟩
      | .ambiguous => return ⟨some "42702",.ambiguous form (h ▸ checked.evidence) numbered⟩
      | .single col =>
        if system : physical col then
          match fit : fits? t [col] with
          | some _ => return ⟨_,.single form (h ▸ checked.evidence) numbered system fit⟩
          | none => none
        else none
      | .hidden =>
        match lookup : fallback? r q with
        | some err => return ⟨err,.fallback form (h ▸ checked.evidence) numbered lookup⟩
        | none => none
      | .typed out =>
        match fit : fits? t out with
        | some true => return ⟨none,.typed form (h ▸ checked.evidence) numbered fit⟩
        | some false => return ⟨some "42P13",.result form (h ▸ checked.evidence) numbered fit⟩
        | none => none
    else none
  | none => none

end SQLean.SystemAttributeContract
