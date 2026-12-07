import SQLean.MutationTreeContract.Spec
import SQLean.WithContract.Checker

namespace SQLean.MutationTreeContract
open Advanced SelectContract

private def outside := unsupported "mutation_target.coverage"
  "The written mutation requires additional write-target, CTE, expression or index catalog rules"

private def arrayUpdate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (t : MutationRelation)
    (sets : List MutationSet) (src : Option From) (pred : Option MutationFilter) (ret : List Advanced.SelectItem)
    (fuel : Nat) : Except Failure ((out : List OutputColumn) × PLift (Body p c ps (.update t sets src pred ret) out)) := do
  match identity : relationName t.path, items : arraySets sets, filter : filterExpr src pred with
  | some (n,ns),some pairs,some cond =>
    let ⟨env⟩ ← checkEnvironment p c ps
    let base ← checkTargetScope fuel p c ps n t.alias ns
    let extra ← checkSource fuel p c ps [] src
    let scope := base.scope ++ extra.scope
    if names : JoinAliasesDistinct base.scope extra.scope then
      if present : pairs ≠ [] then
        match columns : MutationContract.arrayTargets base.scope.output (pairs.map Prod.fst) with
        | none => throw (invalid "mutation_target.columns" "An assignment column is missing or repeated")
        | some cols =>
          let writes ← MutationContract.checkArrayWrites p c ps [] scope fuel (pairs.map Prod.fst) (pairs.map Prod.snd) cols
          let whereClause ← checkPredicateCore _ [] (checkExpressionSubquery fuel p c ps) fuel p ps scope cond
          let result ← checkReturningIn fuel p c ps [] scope ret
          if order : ParameterOrder (base.uses ++ writes.val.interleaved ++ extra.uses ++ whereClause.val ++ result.uses) then
            return ⟨result.output,⟨.updateSubscripts identity env.wellFormed env.collations env.supported base.valid
              extra.valid names items present columns writes.property filter whereClause.property result.valid order⟩⟩
          else throw (invalid "mutation_target.parameters" "Parameter notation is inconsistent")
      else throw outside
    else throw (invalid "postgresql.42712" "Mutation source aliases collide")
  | _,_,_ => throw outside

private def arrayInsert (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (i : WrittenInsert)
    (fuel : Nat) : Except Failure ((out : List OutputColumn) × PLift (Body p c ps (.insert i) out)) := do
  match identity : relationName i.target.path, args : i.columns.mapM arrayTarget, source : oneInput i.source with
  | some (n,ns),some ts,some vs =>
    if simple : i.intoTarget.isNone && i.conflict.isNone then
      if present : ts ≠ [] then
        let ⟨env⟩ ← checkEnvironment p c ps
        let base ← checkTargetScope fuel p c ps n i.target.alias ns
        match columns : MutationContract.arrayTargets base.scope.output ts with
        | none => throw (invalid "mutation_target.columns" "An INSERT target column is missing or repeated")
        | some cols =>
          let writes ← MutationContract.checkArrayWrites p c ps [] .empty fuel ts vs cols
          let result ← checkReturningIn fuel p c ps [] base.scope i.returning
          if order : ParameterOrder (base.uses ++ writes.val.bounds ++ writes.val.values ++ result.uses) then
            return ⟨result.output,⟨.insertSubscripts identity env.wellFormed env.collations env.supported base.valid
              args present source simple columns writes.property result.valid order⟩⟩
          else throw (invalid "mutation_target.parameters" "Parameter notation is inconsistent")
      else throw outside
    else throw outside
  | _,_,_ => throw outside

def check (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (tree : MutationTree) (fuel : Nat) :
    Except Failure (Certificate p c ps tree) := do
  if fuel == 0 then throw exhausted
  match h : issue c tree with
  | some code => throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this mutation during static analysis")
  | none =>
    match low : ordinary tree with
    | some stmt =>
      let cert ← MutationContract.check p c ps stmt fuel
      return ⟨_,h,.mutation low cert.valid⟩
    | none =>
      match original : tree with
      | .derivedRange frame (.common false [(header,child)] _) .. =>
        unless frame.ctes.isEmpty && header.search.isNone && header.cycle.isNone do throw outside
        let some write := ordinary child | throw outside
        discard <| MutationContract.check p c ps write fuel
        throw (invalid "postgresql.0A000" "A data-modifying WITH statement must occur at the top level")
      | .update t xs src pred ret =>
        let ⟨out,v⟩ ← arrayUpdate p c ps t xs src pred ret fuel
        return ⟨out,h,original ▸ v.down⟩
      | .insert i =>
        let ⟨out,v⟩ ← arrayInsert p c ps i fuel
        return ⟨out,h,original ▸ v.down⟩
      | .common recursive bs t =>
        match lowered : bs.mapM binding with
        | none => throw outside
        | some binds =>
          match top : bindingBody t with
          | some body =>
            let cert ← WithContract.check p c ps ⟨recursive,binds,body⟩ fuel none
            return ⟨_,h,original ▸ Body.common lowered top cert.valid⟩
          | none =>
            match flag : recursive, last : ordinary t with
            | false,some (.merge m) =>
              if present : binds ≠ [] then
                if names : (binds.map (·.name)).Nodup then
                  let ⟨env⟩ ← checkEnvironment p c ps
                  let scope ← WithContract.checkBindings p c ps false fuel [] [] binds
                  if usable : scope.unreadable = [] then
                    let body ← MutationContract.analyzeIn fuel p c ps scope.visible (.merge m)
                    if order : ParameterOrder (scope.uses ++ body.uses) then
                      let initialized : WithContract.Bindings p c ps false [] [] binds scope.visible [] scope.uses := by
                        simpa only [usable] using scope.valid
                      let checked := Body.mergeWith present names lowered last env.wellFormed env.collations
                        env.supported initialized body.valid order
                      return ⟨body.output,h,by simpa only [original,flag] using checked⟩
                    else throw (invalid "mutation_target.parameters" "Parameter notation is inconsistent")
                  else throw outside
                else throw (invalid "postgresql.42712" "Duplicate WITH query names")
              else throw outside
            | _,_ => throw outside
      | _ => throw outside

def refute? (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (tree : MutationTree) (code : String) :
    Option (PLift (issue c tree = some code ∧ ¬ ∃ out, Valid p c ps tree out)) := do
  if h : issue c tree = some code then return ⟨h,noResult h⟩ else none

end SQLean.MutationTreeContract
