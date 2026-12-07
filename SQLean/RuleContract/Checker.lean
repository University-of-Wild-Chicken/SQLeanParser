import SQLean.RuleContract.Spec
import SQLean.MutationTreeContract.Checker
import SQLean.UtilityContract
import Lean.Data.Json
namespace SQLean.RuleContract
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)
deriving instance FromJson, ToJson for Target
deriving instance FromJson, ToJson for Entry
deriving instance FromJson, ToJson for State

def decode (source : String) : Except String (Option State) := do
  let some j := (← (← Json.parse source).getObj?).get? "ruleState" | return none
  let s ← fromJson? j
  unless toJson (s : State) == j do throw "Unexpected rewrite catalog fields"
  return some s

private def fail : Error → Failure
  | .kind => invalid "postgresql.42809" "Relation kind disallows this rewrite rule"
  | .privilege => invalid "postgresql.42501" "Insufficient ownership for rule creation"
  | .feature => invalid "postgresql.0A000" "PostgreSQL disallows this rule action or qualification"
  | .definition => invalid "postgresql.42P17" "Invalid rewrite rule definition or output descriptor"
  | .duplicate => invalid "postgresql.42710" "A rule with this name already exists"
  | .viewExists => invalid "postgresql.55000" "View already has an ON SELECT rule"
  | .outside => unsupported "rule.scope" "Additional relation, action, or query rewrite rules are required"

structure RuleRowCertificate (subqueries : SubqueryJudgment) (profile : Profile)
    (params : ParameterEnv) (env : CTEEnv) (row : List Advanced.Expr) (scope : Scope := .empty) where
  cells : List ValuesCell
  uses : List Parameter
  valid : RuleRow subqueries profile params scope env row cells uses

structure RuleRowsCertificate (subqueries : SubqueryJudgment) (profile : Profile)
    (params : ParameterEnv) (env : CTEEnv) (rows : List (List Advanced.Expr)) (scope : Scope := .empty) where
  cells : List (List ValuesCell)
  uses : List Parameter
  valid : RuleRows subqueries profile params scope env rows cells uses

def checkRuleRow (subqueries : SubqueryJudgment) (env : CTEEnv)
    (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (profile : Profile)
    (params : ParameterEnv) (row : List Advanced.Expr) (scope : Scope := .empty) :
    Except Failure (RuleRowCertificate subqueries profile params env row scope) :=
  match fuel with
  | 0 => .error exhausted
  | fuel + 1 => match row with
    | [] => .ok ⟨[], [], .nil⟩
    | expr :: exprs => do
      let head ← checkCompleteExprCore subqueries env checkSubquery fuel profile params scope expr
      let tail ← checkRuleRow subqueries env checkSubquery fuel profile params exprs scope
      .ok ⟨valuesCell expr head.type head.derivation :: tail.cells, head.uses ++ tail.uses,
        .cons head.valid head.collationValid tail.valid⟩

def checkRuleRows (subqueries : SubqueryJudgment) (env : CTEEnv)
    (checkSubquery : SubqueryChecker subqueries env) (fuel : Nat) (profile : Profile)
    (params : ParameterEnv) (rows : List (List Advanced.Expr)) (scope : Scope := .empty) :
    Except Failure (RuleRowsCertificate subqueries profile params env rows scope) :=
  match fuel with
  | 0 => .error exhausted
  | fuel + 1 => match rows with
    | [] => .ok ⟨[], [], .nil⟩
    | row :: rows => do
      let head ← checkRuleRow subqueries env checkSubquery fuel profile params row scope
      let tail ← checkRuleRows subqueries env checkSubquery fuel profile params rows scope
      .ok ⟨head.cells :: tail.cells, head.uses ++ tail.uses, .cons head.valid tail.valid⟩

private def actions (p : Profile) (ts : Catalog) (s : State) (tab : Target) (e : RuleEvent) (cols : List OutputColumn) (fuel : Nat) :
    (as : List (RuleAction WithBody MutationTree)) → Except Failure {os // ActionsValid p ts s e cols as os}
  | [] => pure ⟨[],.nil⟩
  | a::as => do
    let head ← action a
    let tail ← actions p ts s tab e cols fuel as
    return ⟨head.val::tail.val,.cons head.property tail.property⟩
where
  action : (a : RuleAction WithBody MutationTree) → Except Failure {out // ActionValid p ts s e cols a out}
    | .notify n payload => do
      let .ok cert := UtilityContract.check (.notify n payload) | throw (fail .outside)
      return ⟨[],.notify cert.valid⟩
    | .mutation tree => do
      if ht : writtenTargets s fuel tree = true then
        if hc : ts.all (fun t => !(["old","new"].contains t.name)) = true then
          if let some (n,replacement) := transitionCTE tab tree then
            let _ ← MutationTreeContract.check p ts [] replacement fuel
            throw (fail (if allows e n then .feature else .definition))
          let cert ← MutationTreeContract.check p ts [] tree fuel
          return ⟨cert.output,.written ht hc cert.valid⟩
      throw (fail .outside)
    | .statement b => do
      match he : b with
      | .insert i =>
        if h : plainInsert i = true then
          if ht : ordinaryMutation s i.table i.schema = true then
            let dest ← checkSource fuel p ts [] [] (some (.table i.table none [] i.schema))
            let src := expandInput cols i.source
            if allowed : allowedInput e i.source = true then
              let values ← MutationContract.checkInput fuel p ts [] [] (actionScope e cols) dest.scope.output i.columns src
              if hd : dest.uses = [] then
                if hv : values.val = [] then return ⟨[],he.symm ▸ ActionValid.insert h ht (hd ▸ dest.valid) allowed (hv ▸ values.property)⟩
            else
              let _ ← MutationContract.checkInput fuel p ts [] [] (actionScope .update cols) dest.scope.output i.columns src
              throw (fail .definition)
          throw (fail .outside)
      | .query q =>
        if let .values rs := q.body then
          if eq : q = {body := .values rs} then
            let expanded := rs.map (·.flatMap (expandCell cols))
            if shape : valuesShape expanded = true then
              if allowed : rs.all (allowedCells e) = true then
                let checked ← checkRuleRows NoSubqueries [] noSubqueryChecker fuel p [] expanded (actionScope e cols)
                let types ← checkValuesColumns fuel 0 (valuesTranspose checked.cells)
                if empty : checked.uses = [] then
                  return ⟨types.val,he.symm ▸ eq.symm ▸ ActionValid.values allowed shape (empty ▸ checked.valid) types.property⟩
              else
                let checked ← checkRuleRows NoSubqueries [] noSubqueryChecker fuel p [] expanded (actionScope .update cols)
                let _ ← checkValuesColumns fuel 0 (valuesTranspose checked.cells)
                throw (fail .definition)
            else throw (invalid "postgresql.42601" "VALUES rows expand to inconsistent widths")
      | _ => pure ()
      if ht : actionTarget s b = true then
        if hc : ts.all (fun t => !(["old","new"].contains t.name)) = true then
          let cert ← WithContract.analyze fuel p ts [] [] b
          if hv : cert.uses = [] then return ⟨cert.output,.body ht hc (hv ▸ cert.valid)⟩
      throw (fail .outside)

def check (p : Profile) (ts : Catalog) (state : Option State) (c : Definition) (fuel : Nat) :
    Except Failure (Certificate p ts state c) := do
  if fuel == 0 then throw exhausted
  match hs : state with
  | none => throw (unsupported "rule.catalog" "Supply the rule catalog and target relations")
  | some s =>
    if wf : legal ts s = true then
      let ⟨env⟩ ← checkEnvironment p ts []
      match ht : resolve s c.relation with
      | none => throw (fail .outside)
      | some t =>
        let src ← checkSource fuel p ts [] [] (some (.table t.name none [] (some t.schema)))
        let w ← checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p [] (rowScope c.event src.scope.output) c.predicate
        let a ← actions p ts s t c.event src.scope.output fuel c.actions
        match hi : install s t c src.scope.output a.val with
        | .error err => throw (fail err)
        | .ok rows =>
          if out : legal ts {s with rules := rows} = true then
            if z : src.uses = [] then
              if zw : w.val = [] then return ⟨s,t,src.scope,a.val,rows,hs,⟨env.wellFormed,env.supported,env.collations⟩,
                wf,ht,z ▸ src.valid,zw ▸ w.property,a.property,hi,out⟩
          throw (fail .outside)
    else throw (invalid "rule.catalog" "Inconsistent relation and rule inventory")
end SQLean.RuleContract
