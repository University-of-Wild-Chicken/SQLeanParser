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
    match target : pathTarget item with
    | some (name,keys,es,label) =>
      match callee : pathSetName? p name with
      | some fn =>
        let child := checkExpressionSubquery (n+1) p cat params env
        let values ← checkExprListCore _ env child (n+1) params scope es
        let effects ← checkCollationListCore _ env child (n+1) p params scope es
        match shape : pathSetColumn? fn keys (scalarInputs es values.types) (es.map pgStringLiteral) with
        | some _ =>
          if same : effects.types = values.types then
            if names : ∀ k ∈ label, k ≠ "" ∧ k.utf8ByteSize < 64 then
              let tail ← checkItems p cat params env scope n rest
              return ⟨_,_,.pathQuery target callee values.valid (same ▸ effects.valid) shape names tail.valid⟩
          throw (unsupported "jsonpath_input" "SQL/JSON path output needs a normalized alias and argument collations")
        | none =>
          if keys.all Option.isNone then
            if let some state := populateRecordError? fn (scalarInputs es values.types) (es.map functionStringLiteral) then
              throw (invalid ("postgresql." ++ state) "Invalid JSON record argument or literal input")
          throw (unsupported "jsonpath_input" "SQL/JSON path arguments require further input or binding rules")
      | none => pure ()
    | none => pure ()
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
    match form : item with
    | .expression (.call path [.call name [arg]]) alias =>
      if wrapper : unnestWrapper path then
        if fn : builtin name then
          let head ← checkCompleteExprCore _ env (checkExpressionSubquery (n + 1) p cat params env)
            (n + 1) p params scope arg
          match element : unnestType head.type with
          | some elem =>
            let result? := wrappedColumn? path alias elem
            if result : result?.isSome then
              if label : ∀ nm ∈ alias, nm ≠ "" ∧ nm.utf8ByteSize < 64 then
                let tail ← checkItems p cat params env scope n rest
                return ⟨_,_, form.symm ▸ Items.wrappedUnnest wrapper fn head.valid head.collationValid element (Option.some_get result).symm label tail.valid⟩
              throw (unsupported "unnest_alias" "The target label needs PostgreSQL identifier normalization")
            else
              throw (unsupported "unnest_wrapper" "A scalar wrapper needs an applicable signature")
          | none => throw (unsupported "unnest_argument" "Expected an array, vector or multirange")
    | _ => pure ()
    match h : item with
    | .expression (.call name [arg]) alias =>
      if fn : builtin name then
        let head ← checkCompleteExprCore _ env (checkExpressionSubquery (n + 1) p cat params env)
          (n + 1) p params scope arg
        match element : unnestType head.type with
        | some _ =>
          if label : ∀ nm ∈ alias, nm ≠ "" ∧ nm.utf8ByteSize < 64 then
            let tail ← checkItems p cat params env scope n rest
            return ⟨_, _, h.symm ▸ Items.unnest fn head.valid head.collationValid element label tail.valid⟩
          else throw (unsupported "unnest_alias" "The target label needs PostgreSQL identifier normalization")
        | _ => throw (unsupported "unnest_argument" "Expected an array, vector or multirange")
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
  | ⟨.select ⟨items, src, cond, [], none, false, []⟩, [], false, orders, limit, offset, [], offsetFirst⟩ =>
    if present : items.any direct then
      -- Standalone ordered calls and missing-table dependencies have a
      -- separate catalog proof. Extend ordering only over supplied sources.
      if !orders.isEmpty && (cat.isEmpty || src.isNone) then throw gap
      let source ← checkSource fuel p cat params env src
      let cols ← checkItems p cat params env source.scope fuel items
      let pred ← checkPredicateCore _ env (checkExpressionSubquery fuel p cat params env) fuel p params source.scope cond
      -- Sorting may bind a projected set column or a nonprojected
      -- source expression. The latter never widens the output row.
      let sorting ← checkOrdersCore _ env (checkExpressionSubquery fuel p cat params env)
        fuel p params source.scope items cols.output false orders
      -- The projection expands per source row. Pagination has empty
      -- row scope and follows the projection in parameter order.
      let checkPage := checkPaginationCore (QueryValid p cat params) env
        (checkExpressionSubquery fuel p cat params env) fuel p params
      let lim ← checkPage limit
      let off ← checkPage offset
      return ⟨_, _, h.symm ▸ Valid.select (offsetFirst := offsetFirst) present source.valid cols.valid
        pred.property sorting.property lim.property off.property⟩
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
