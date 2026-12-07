import SQLean.MutationContract.Spec
import SQLean.SetReturningContract.Checker

namespace SQLean.MutationContract
open Advanced SelectContract

private def assignmentGap := unsupported "assignment_cast"
  "This assignment needs a PostgreSQL assignment cast or literal input conversion outside the profile"

private def checkWriteInputs (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) (child : SubqueryChecker (QueryValid profile catalog params) env) :
    (fuel : Nat) → (exprs : List (Option Advanced.Expr)) → (columns : List OutputColumn) →
    Except Failure {uses // WriteInputs profile catalog params env scope exprs columns uses}
  | 0, _, _ => .error exhausted
  | _ + 1, [], [] => .ok ⟨[], .nil⟩
  | fuel + 1, none :: exprs, _ :: columns => do
      let rest ← checkWriteInputs profile catalog params env scope child fuel exprs columns
      return ⟨rest.val, .defaultValue rest.property⟩
  | fuel + 1, some .setToDefault :: exprs, _ :: columns => do
      let rest ← checkWriteInputs profile catalog params env scope child fuel exprs columns
      return ⟨rest.val, .defaultExpr rest.property⟩
  | fuel + 1, some expr :: exprs, column :: columns => do
      let head ← checkCompleteExprCore _ env child fuel profile params scope expr
      if cast : assignable expr head.type column.type.base = true then
        let rest ← checkWriteInputs profile catalog params env scope child fuel exprs columns
        return ⟨head.uses ++ rest.val, .cons head.valid head.collationValid cast rest.property⟩
      else throw assignmentGap
  | _ + 1, _, _ => .error (invalid "write_arity" "Input row width differs from the target list")

def checkWrites (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) (child : SubqueryChecker (QueryValid profile catalog params) env)
    (fuel : Nat) (exprs : List Advanced.Expr) (columns : List OutputColumn) :=
  checkWriteInputs profile catalog params env scope child fuel (exprs.map some) columns

private def checkRows (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (valueScope : SelectContract.Scope) (columns : List OutputColumn) (child : SubqueryChecker (QueryValid profile catalog params) env) :
    (fuel : Nat) → (rows : List (List (Option Advanced.Expr))) →
    Except Failure {uses // InsertRows profile catalog params env valueScope columns rows uses}
  | 0, _ => .error exhausted
  | _ + 1, [] => .ok ⟨[], .nil⟩
  | fuel + 1, row :: rows => do
      let head ← checkWriteInputs profile catalog params env valueScope child fuel row columns
      let rest ← checkRows profile catalog params env valueScope columns child fuel rows
      return ⟨head.val ++ rest.val, .cons head.property rest.property⟩

private def badTargets := invalid "write_targets"
  "Write targets must identify distinct columns and match the supplied row width"

def checkInput (fuel : Nat) (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (valueScope : SelectContract.Scope) (columns : List OutputColumn) (names : List Name) (input : InsertSource) :
    Except Failure {uses // InsertInput profile catalog params env valueScope columns names input uses} := do
  let child := checkExpressionSubquery fuel profile catalog params env
  match form : input with
  | .defaultValues =>
    if h : names = [] then return ⟨[], by rw [form, h]; exact .defaults⟩
    else throw (invalid "default_values_targets" "DEFAULT VALUES has no explicit target list")
  | .values [] | .valuesWithDefaults [] => throw (invalid "write_arity" "INSERT VALUES requires at least one row")
  | .values (first :: rest) =>
    if nonempty : first ≠ [] then
      match targets : insertTargets columns names first.length with
      | some written =>
        let checked ← checkRows profile catalog params env valueScope written child fuel ((first :: rest).map (List.map some))
        return ⟨checked.val, form.symm ▸ .values nonempty targets checked.property⟩
      | none => throw badTargets
    else throw (invalid "write_arity" "A VALUES row must be nonempty")
  | .valuesWithDefaults (first :: rest) =>
    if nonempty : first ≠ [] then
      match targets : insertTargets columns names first.length with
      | some written =>
        let checked ← checkRows profile catalog params env valueScope written child fuel (first :: rest)
        return ⟨checked.val, form.symm ▸ .defaultsInRows nonempty targets checked.property⟩
      | none => throw badTargets
    else throw (invalid "write_arity" "A VALUES row must be nonempty")
  | .query source =>
    if SetReturningContract.handles source then
      let checked ← SetReturningContract.analyze fuel profile catalog params env source
      match targets : insertTargets columns names checked.output.length with
      | some written =>
        if casts : assignableOutputs checked.output written = true then
          return ⟨checked.uses, form.symm ▸ .projectSet checked.valid targets casts⟩
        else throw assignmentGap
      | none => throw badTargets
    let checked ← child source
    match targets : insertTargets columns names checked.output.length with
    | some written =>
      if casts : assignableOutputs checked.output written = true then
        return ⟨checked.uses, form.symm ▸ .query checked.valid targets casts⟩
      else throw assignmentGap
    | none => throw badTargets

private def checkConflictAction (fuel : Nat) (profile : Profile) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (env : CTEEnv) (scope : SelectContract.Scope) :
    (action : ConflictAction) → Except Failure {uses // ConflictActionValid profile catalog params env scope action uses}
  | .nothing => .ok ⟨[], .nothing⟩
  | .update assignments cond => do
    if nonempty : assignments ≠ [] then
      match targets : namedTargets scope.output (assignments.map Advanced.Assignment.column) with
      | none => throw badTargets
      | some written =>
        let child := checkExpressionSubquery fuel profile catalog params env
        let writes ← checkWrites profile catalog params env (upsertScope scope) child fuel (assignments.map Advanced.Assignment.value) written
        let pred ← checkPredicateCore _ env child fuel profile params (upsertScope scope) cond
        return ⟨_, .update nonempty targets writes.property pred.property⟩
    else throw (invalid "empty_assignment" "A conflict update needs an assignment")

private def checkConflict (fuel : Nat) (profile : Profile) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (env : CTEEnv) (name : Name) (schema : Option Name)
    (scope : SelectContract.Scope) : (clause : Option OnConflict) →
    Except Failure {uses // ConflictValid profile catalog params env name schema scope clause uses}
  | none => .ok ⟨[], .absent⟩
  | some ⟨none, .nothing, none⟩ => .ok ⟨[], .untargeted⟩
  | some ⟨none, .update .., none⟩ => .error (invalid "postgresql.42601" "ON CONFLICT DO UPDATE requires an inference specification or constraint name")
  | some ⟨none, _, _⟩ => .error (invalid "conflict_target" "This conflict action needs an inference target")
  | some ⟨some target, action, cond⟩ => do
    match resolved : catalog.filter (fun t => t.matchesReference name schema) with
    | [table] =>
      if shape : inferenceShape target cond then
        let inference : {uses // InferenceValid profile catalog params env scope cond uses} ← match h : cond with
          | none => pure ⟨[], h.symm ▸ .absent⟩
          | some e => do
            let val ← checkCompleteExprCore _ env (checkExpressionSubquery fuel profile catalog params env)
              fuel profile params scope e
            pure ⟨val.uses, h.symm ▸ .present val.valid val.collationValid⟩
        if index : matchesArbiter table target then
          let update ← checkConflictAction fuel profile catalog params env scope action
          return ⟨_, .targeted resolved index shape inference.property update.property⟩
        else throw (unsupported "on_conflict" "No represented unconditional unique index matches this arbiter")
      else throw (unsupported "on_conflict_predicate" "Arbiter predicate requires additional index expression rules")
    | _ => throw (invalid "conflict_relation" "Arbiter target must resolve to a unique table")

def checkArrayWriteType (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) (col : OutputColumn) (fuel : Nat) (indices : List Subscript) :
    Except Failure ((ty : ScalarType) × {uses // ArrayWriteType p catalog params env scope col indices ty uses}) := do
  if plain : indices = [] then
    return ⟨col.type.base,⟨[],by subst indices; exact .whole⟩⟩
  else
    match base : col.type.base with
    | .array elem =>
      if lim : indices.length ≤ 6 then
        let child := checkExpressionSubquery fuel p catalog params env
        let bounds ← checkSubscriptsCore _ env child fuel params scope indices
        let coll ← checkCollationListCore _ env child fuel p params scope (indices.flatMap Subscript.expressions)
        return ⟨_,⟨_,.array base plain lim bounds.valid coll.valid⟩⟩
      else throw (invalid "write_dimensions" "An array write has at most six dimensions")
    | _ => throw (unsupported "write_subscript_type" "The target requires its PostgreSQL subscripting handler")

def checkArrayWrites (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) : (fuel : Nat) → (ts : List ArrayWriteTarget) →
    (vs : List Advanced.Expr) → (cs : List OutputColumn) → Except Failure {order // ArrayWrites p catalog params env scope ts vs cs order}
  | 0, _, _, _ => .error exhausted
  | _+1, [], [], [] => pure ⟨_,.nil⟩
  | fuel+1, t :: ts, v :: vs, c :: cs => do
    let ⟨ty,bounds⟩ ← checkArrayWriteType p catalog params env scope c fuel t.indices
    if allowed : t.indices.isEmpty || !(v matches .setToDefault) then
      let rhs ← checkWrites p catalog params env scope (checkExpressionSubquery fuel p catalog params env)
        fuel [v] [{c with type := ⟨ty,true⟩}]
      let tail ← checkArrayWrites p catalog params env scope fuel ts vs cs
      return ⟨_,.cons bounds.property allowed rhs.property tail.property⟩
    else throw (invalid "write_subscript_default" "An array subscript cannot receive DEFAULT")
  | _+1, _, _, _ => .error (invalid "write_arity" "Input row width differs from the target list")

private def checkMergeAction (fuel : Nat) (profile : Profile) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (env : CTEEnv) (target source : SelectContract.Scope)
    (action : MergeAction) :
    Except Failure {uses // MergeActionValid profile catalog params env target source action uses} := do
  let child := checkExpressionSubquery fuel profile catalog params env
  match form : action with
  | .nothing _ => return ⟨[], form.symm ▸ .nothing⟩
  | .delete => return ⟨[], form.symm ▸ .delete⟩
  | .insertDefaults => return ⟨[], form.symm ▸ .defaults⟩
  | .insertTargets ts values _ =>
    if present : ts ≠ [] then
      match targets : arrayTargets target.output ts with
      | some cols =>
        let writes ← checkArrayWrites profile catalog params env source fuel ts values cols
        return ⟨writes.val.bounds ++ writes.val.values,form.symm ▸ .insertArray targets present writes.property⟩
      | none => throw (unsupported "array_write_targets" "Resolve the indexed target columns, including repeated base targets")
    else throw badTargets
  | .updateSets xs =>
    match projected : mergeAssignedValues xs with
    | none => throw (unsupported "merge_group_assignment" "Grouped writes require a target descriptor and a resolved row source")
    | some pairs =>
      if present : pairs ≠ [] then
        match targets : namedTargets target.output (pairs.map Prod.fst) with
        | some columns =>
          let writes ← checkWrites profile catalog params env (target ++ source) child fuel (pairs.map Prod.snd) columns
          return ⟨writes.val, form.symm ▸ .groups projected present targets writes.property⟩
        | none => throw badTargets
      else throw badTargets
  | .updateTargets xs =>
    if present : xs ≠ [] then
      match targets : arrayTargets target.output (xs.map Prod.fst) with
      | some cols =>
        let writes ← checkArrayWrites profile catalog params env (target ++ source) fuel (xs.map Prod.fst) (xs.map Prod.snd) cols
        return ⟨writes.val.interleaved,form.symm ▸ .updateArray targets present writes.property⟩
      | none => throw (unsupported "array_write_targets" "Resolve the indexed target columns, including repeated base targets")
    else throw badTargets
  | .insert names values _ =>
    if nonempty : values ≠ [] then
      match targets : insertTargets target.output names values.length with
      | some written =>
        let writes ← checkWrites profile catalog params env source child fuel values written
        return ⟨writes.val, form.symm ▸ .insert nonempty targets writes.property⟩
      | none => throw badTargets
    else throw (invalid "write_arity" "MERGE INSERT needs at least one value")
  | .update assignments =>
    if nonempty : assignments ≠ [] then
      match targets : namedTargets target.output (assignments.map Advanced.Assignment.column) with
      | some written =>
        let writes ← checkWrites profile catalog params env (target ++ source) child fuel
          (assignments.map Advanced.Assignment.value) written
        return ⟨writes.val, form.symm ▸ .update nonempty targets writes.property⟩
      | none => throw badTargets
    else throw (invalid "empty_assignment" "MERGE UPDATE needs an assignment")

private def checkMergeClauses (profile : Profile) (catalog : Catalog)
    (params : SelectContract.ParameterEnv) (env : CTEEnv) (target source : SelectContract.Scope) :
    (fuel : Nat) → (clauses : List MergeWhen) →
      Except Failure {uses // MergeWhenValid profile catalog params env target source clauses uses}
  | 0, _ => .error exhausted
  | _ + 1, [] => .ok ⟨[], .nil⟩
  | fuel + 1, clause :: rest => do
    if reachable : clause.condition.isSome ||
        rest.all (fun later => later.action.matched != clause.action.matched) then
      let scope := if clause.action.matched then target ++ source else source
      let child := checkExpressionSubquery fuel profile catalog params env
      let predicate ← checkPredicateCore _ env child fuel profile params scope clause.condition
      let action ← checkMergeAction fuel profile catalog params env target source clause.action
      let tail ← checkMergeClauses profile catalog params env target source fuel rest
      return ⟨predicate.val ++ action.val ++ tail.val, .cons reachable predicate.property action.property tail.property⟩
    else throw (invalid "unreachable_when" "An unconditional MERGE branch precedes another branch of the same kind")

structure Analysis (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (statement : Advanced.Statement) where
  output : List OutputColumn
  uses : List Parameter
  valid : BodyValidIn profile catalog params env statement output uses

def analyzeIn (fuel : Nat) (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (statement : Advanced.Statement) : Except Failure (Analysis profile catalog params env statement) := do
  let target := checkTargetScope fuel profile catalog params
  let child := checkExpressionSubquery fuel profile catalog params env
  let predicate := checkPredicateCore _ env child fuel profile params
  let returning := checkReturningIn fuel profile catalog params env
  match form : statement with
  | .merge m =>
    let t ← target m.table m.alias m.schema
    match sourceName : mergeSourceName m.source with
    | none => throw (unsupported "merge_source" "MERGE supports a base table or a named non-LATERAL derived source")
    | some relation =>
      if distinctName : relation ≠ m.alias.getD m.table then
        let source ← checkSource fuel profile catalog params env (some m.source)
        let join ← predicate (t.scope ++ source.scope) (some m.on)
        if nonempty : m.clauses ≠ [] then
          let actions ← checkMergeClauses profile catalog params env t.scope source.scope fuel m.clauses
          return ⟨[], t.uses ++ source.uses ++ join.val ++ actions.val, form.symm ▸
            .merge t.valid sourceName distinctName source.valid join.property nonempty actions.property⟩
        else throw (invalid "empty_merge" "MERGE needs at least one WHEN clause")
      else throw (invalid "duplicate_relation_alias" "MERGE target and source cannot have the same relation name")
  | .delete d =>
    let t ← target d.table d.alias d.schema
    let source ← checkSource fuel profile catalog params env d.usingSource
    if names : JoinAliasesDistinct t.scope source.scope then
      let scope := t.scope ++ source.scope
      let condition ← predicate scope d.whereClause
      let result ← returning scope d.returning
      return ⟨result.output, t.uses ++ source.uses ++ condition.val ++ result.uses, form.symm ▸
        .delete t.valid source.valid names condition.property result.valid⟩
    else throw (invalid "duplicate_relation_alias" "A mutation target and its sources must have compatible relation names")
  | .update u =>
    let t ← target u.table u.alias u.schema
    let source ← checkSource fuel profile catalog params env u.fromSource
    if names : JoinAliasesDistinct t.scope source.scope then
      let scope := t.scope ++ source.scope
      if nonempty : u.assignments ≠ [] then
        match targets : namedTargets t.scope.output (u.assignments.map Advanced.Assignment.column) with
        | none => throw badTargets
        | some written =>
          let writes ← checkWrites profile catalog params env scope child fuel
            (u.assignments.map Advanced.Assignment.value) written
          let condition ← predicate scope u.whereClause
          let result ← returning scope u.returning
          return ⟨result.output, t.uses ++ writes.val ++ source.uses ++ condition.val ++ result.uses, form.symm ▸
            .update t.valid source.valid names nonempty targets writes.property condition.property result.valid⟩
      else throw (invalid "empty_assignment" "UPDATE needs at least one assignment")
    else throw (invalid "duplicate_relation_alias" "A mutation target and its sources must have compatible relation names")
  | .insert i =>
    if header : i.headerAllowed then
      let t ← target i.table i.alias i.schema
      let writes ← checkInput fuel profile catalog params env .empty t.scope.output i.columns i.source
      let conflict ← checkConflict fuel profile catalog params env i.table i.schema t.scope i.onConflict
      let result ← returning t.scope i.returning
      return ⟨result.output, t.uses ++ writes.val ++ conflict.val ++ result.uses, form.symm ▸
        .insert header t.valid writes.property conflict.property result.valid⟩
    else throw (invalid "postgresql.42601" "DEFAULT VALUES follows the INSERT target directly")
  | _ => throw (unsupported "coverage.statement" "This mutation contract covers INSERT, UPDATE, DELETE and MERGE")

def check (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) (fuel : Nat := 1024) :
    Except Failure (Certificate profile catalog params statement) := do
  if fuel = 0 then throw exhausted
  let ⟨env⟩ ← checkEnvironment profile catalog params
  let result ← analyzeIn fuel profile catalog params [] statement
  if ordered : ParameterOrder result.uses then
    return ⟨result.output, .certified env.wellFormed env.collations env.supported result.valid ordered⟩
  else throw (invalid "parameter_notation" "Mutation parameters must use a consistent notation in written order")

end SQLean.MutationContract
