import SQLean.SetReturningContract.Spec
import SQLean.RenderContract.Admissibility
import SQLean.SelectContract.Checker

namespace SQLean.SetReturningContract
open Advanced SelectContract

structure Projection (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem) where
  output : List OutputColumn
  uses : List Parameter
  valid : Items p cat params env scope items output uses

def checkItems (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) : (fuel : Nat) → (items : List Advanced.SelectItem) →
    Except Failure (Projection p cat params env scope items)
  | _, [] => .ok ⟨[], [], .nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, item :: rest => do
    if ordinary : direct item = false then
      let head ← checkReturningIn (n + 1) p cat params env scope [item]
      let tail ← checkItems p cat params env scope n rest
      return ⟨_, _, .scalar ordinary head.valid tail.valid⟩
    match form : item with
    | .expression (.call path args) label =>
      if fn : series path then
        let child := checkExpressionSubquery (n+1) p cat params env
        let values ← checkExprListCore _ env child (n+1) params scope args
        let effects ← checkCollationListCore _ env child (n+1) p params scope args
        match signature : seriesElement? values.types with
        | some _base =>
          if same : effects.types = values.types then
            if names : ∀ k ∈ label, k ≠ "" ∧ k.utf8ByteSize < 64 then
              let tail ← checkItems p cat params env scope n rest
              return ⟨_,_,form.symm ▸ Items.generateSeries fn values.valid (same ▸ effects.valid) signature names tail.valid⟩
          throw (unsupported "generate_series_metadata" "The argument collations or target label require more metadata")
        | none => throw (unsupported "generate_series_overload" "A series target requires a registered argument signature")
    | _ => pure ()
    match h : item with
    | .expression (.call name [arg]) alias =>
      if fn : builtin name then
        let head ← checkCompleteExprCore _ env (checkExpressionSubquery (n + 1) p cat params env)
          (n + 1) p params scope arg
        match ht : head.type with
        | some ⟨.array _, _⟩ =>
          if label : ∀ nm ∈ alias, nm ≠ "" ∧ nm.utf8ByteSize < 64 then
            let tail ← checkItems p cat params env scope n rest
            return ⟨_, _, h.symm ▸ Items.unnest fn (ht ▸ head.valid) (ht ▸ head.collationValid) label tail.valid⟩
          else throw (unsupported "unnest_alias" "The target label needs PostgreSQL identifier normalization")
        | _ => throw (unsupported "unnest_argument" "Expected an array of a registered PostgreSQL scalar type")
      else throw (unsupported "set_returning_function" "Expected the built-in unnest function")
    | _ => throw (unsupported "unnest_signature" "A SELECT target calls unnest with one array argument")

structure Analysis (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (q : Advanced.Query) where
  output : List OutputColumn
  uses : List Parameter
  valid : Valid p cat params env q output uses

def analyze (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (q : Advanced.Query) : Except Failure (Analysis p cat params env q) := do
  if fuel = 0 then throw exhausted
  let _ ← (RenderContract.inspectQuery q).mapError (fun _ =>
    unsupported "set_returning_representation" "The query requires additional PostgreSQL representation rules")
  let gap := unsupported "set_returning_select" "Expected direct unnest targets in a plain SELECT"
  match h : q with
  | ⟨.select ⟨items, src, cond, [], none, false, []⟩, [], false, [], none, none, [], false⟩ =>
    if present : items.any direct then
      let source ← checkSource fuel p cat params env src
      let cols ← checkItems p cat params env source.scope fuel items
      let pred ← checkPredicateCore _ env (checkExpressionSubquery fuel p cat params env) fuel p params source.scope cond
      return ⟨_, _, h.symm ▸ Valid.select present source.valid cols.valid pred.property⟩
    else throw gap
  | _ => throw gap

def check (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Except Failure (Certificate p cat params q) := do
  let ⟨env⟩ ← checkEnvironment p cat params
  let body ← analyze fuel p cat params [] q
  if order : ParameterOrder body.uses then
    return ⟨body.output, body.uses, env.wellFormed, env.supported, env.collations, body.valid, order⟩
  else throw (invalid "parameter_notation" "Use one parameter notation in lexical order")

end SQLean.SetReturningContract
