import SQLean.DDLContract.Checker
import SQLean.MutationTreeContract.Checker
import SQLean.WindowContract.Checker
import SQLean.AggregateContract.Checker
import SQLean.MaintenanceContract.Checker
import SQLean.CursorContract.Checker
import SQLean.RoutineContract.Spec
import SQLean.UtilityContract
import SQLean.WithContract.Checker
import SQLean.PLpgSQL.Checker

namespace SQLean.DerivedQuery
open Advanced SelectContract

private structure ProjectionResult (p : Profile) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem)
    (pred : Option Advanced.Expr) (orders : List Advanced.OrderBy) where
  out : List OutputColumn
  uses : List Parameter
  tailUses : List Parameter
  proof : Projection p params scope items pred orders out uses tailUses

private def project? (fuel : Nat) (p : Profile) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) (items : List Advanced.SelectItem)
    (pred : Option Advanced.Expr) (orders : List Advanced.OrderBy) :
    Option (ProjectionResult p params scope items pred orders) := do
  let cols ← (checkItemsCore NoSubqueries [] noSubqueryChecker fuel p params scope items).toOption
  let cond ← (checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p params scope pred).toOption
  let sort ← (checkOrdersCore NoSubqueries [] noSubqueryChecker fuel p params scope
    items cols.output false orders).toOption
  let coll ← (checkOrdersCollationCore NoSubqueries [] noSubqueryChecker fuel p params scope
    cols.inputs orders).toOption
  return ⟨_,_,_,.typed cols.valid cols.inputValid cond.property sort.property coll.property⟩

private structure RowResult (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (q : Advanced.Query) where
  out : List OutputColumn
  uses : List Parameter
  proof : Rows p cat params env q out uses

private def rows? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (q : Advanced.Query) : Option (RowResult p cat params env q) := do
  if let .ok result := checkQueryIn fuel p cat params env q then
    return ⟨_,_,.ordinary result.valid⟩
  if empty : env = [] then
    if let .ok agg := AggregateContract.analyze p cat params fuel q then
      return ⟨_,_,.aggregate empty agg.proof⟩
    match form : q with
    | ⟨.select ⟨[.all none none],some (.derived sub alias [] false),none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ =>
      if named : NominalContract.nameOK alias then
        let agg ← (AggregateContract.analyze p cat params fuel sub).toOption
        return ⟨_,_,by rw [form]; exact .derivedAggregate empty agg.proof named⟩
    | _ => pure ()
  match shape : lateral? q with
  | none => none
  | some f =>
    let left ← (checkSource fuel p cat params env (some f.left)).toOption
    let localInput ← (checkSource fuel p cat params (CTEEnv.nested env) f.inner.source).toOption
    if unique : JoinAliasesDistinct left.scope localInput.scope then
      let inner ← project? fuel p params (left.scope ++ localInput.scope) f.inner.items f.inner.whereClause []
      if names : ColumnAliasesValid f.names inner.out then
        let right := f.scope inner.out
        if distinct : JoinAliasesDistinct left.scope right then
          let onTest ← (checkPredicateCore NoSubqueries [] noSubqueryChecker fuel p params
            (left.scope ++ right) f.onClause).toOption
          let outer ← project? fuel p params (joinScope f.kind left.scope right) f.items f.predicate f.orders
          return ⟨_,_,.lateral shape left.valid localInput.valid unique inner.proof names distinct onTest.property outer.proof⟩
        else none
      else none
    else none

private structure PartResult (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (q : Advanced.Query) where
  out : List OutputColumn
  uses : List Parameter
  plan : LockPlan
  proof : Part p cat params env q out uses plan

private def part? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (q : Advanced.Query) : Option (PartResult p cat params env q) := do
  let rows ← rows? fuel p cat params env {q with locking := []}
  match marks : locking env q with
  | none => none
  | some plan => return ⟨_,_,plan,rows.proof,marks⟩

private structure Result (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  out : List OutputColumn
  uses : List Parameter
  plan : LockPlan
  analysis : Analysis p cat params q out uses plan

private def analysis? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Option (Result p cat params q) := do
  guard (fuel > 0)
  match names : q.ctes.head? with
  | none =>
    let main ← part? fuel p cat params [] q
    return ⟨_,_,_,.plain (List.head?_eq_none_iff.mp names) main.proof⟩
  | some h =>
    if good : ordered q h then
      let child ← part? fuel p cat params [] h.query
      if aliases : ColumnAliasesValid h.columns child.out then
        let main ← part? fuel p cat params (extend h child.out) (tail q)
        return ⟨_,_,_,.cte names good child.proof aliases main.proof⟩
      else none
    else none

inductive Decision (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) where
  | typed (out : List OutputColumn) (uses : List Parameter) (plan : LockPlan)
      (proof : Valid p cat params q out uses plan)
  | forbidden (environment : EnvironmentEvidence p cat params) (out : List OutputColumn) (uses : List Parameter)
      (valid : Analysis p cat params q out uses .forbidden) (order : ParameterOrder uses)

  | binding (environment : EnvironmentEvidence p cat params) (state : String)
      (failed : NameFailure p cat params q state)

private def nameFailure? (fuel : Nat) (p : Profile) (cat : Catalog)
    (params : SelectContract.ParameterEnv) (q : Advanced.Query) :
    Option {state // NameFailure p cat params q state} := do
  match form : lateral? q with
  | some f =>
    if simple : f.inner.source = none then
      let left ← (checkSource fuel p cat params [] (some f.left)).toOption
      match localField : fieldFailure left.scope f.inner.items with
      | some state => return ⟨state,.localField form simple left.valid localField⟩
      | none =>
        let inner ← project? fuel p params left.scope f.inner.items f.inner.whereClause []
        match failed : jointFailure f left.scope inner.out with
        | some state => return ⟨state,.joint form simple left.valid inner.proof failed⟩
        | none => none
    else none
  | none =>
    match bound : q.ctes.head? with
    | some h =>
      if names : ordered q h then
        let child ← part? fuel p cat params [] h.query
        if ok : child.plan ≠ .forbidden ∧ ColumnAliasesValid h.columns child.out then
          match failed : cteFailure h child.out (tail q) with
          | some state => return ⟨state,.cte bound names child.proof ok.1 ok.2 failed⟩
          | none => none
        else none
      else none
    | none => none

def check? (fuel : Nat) (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (q : Advanced.Query) :
    Option (Decision p cat params q) := do
  let ⟨env⟩ ← (checkEnvironment p cat params).toOption
  guard (fuel > 0)
  if params.isEmpty then
    if let some failed := nameFailure? fuel p cat params q then
      return .binding env failed.val failed.property
  let result ← analysis? fuel p cat params q
  if order : ParameterOrder result.uses then
    if permitted : result.plan ≠ .forbidden then
      return .typed result.out result.uses result.plan
        ⟨env.wellFormed,env.collations,env.supported,result.analysis,order,permitted⟩
    else return .forbidden env result.out result.uses ((Decidable.of_not_not permitted) ▸ result.analysis) order
  else none

def applies (code : String) (q : Advanced.Query) :=
  ["lateral_source","derived_locking","cte_planning_lock"].contains code ||
    (["aggregate","group_by"].contains code && (!q.ctes.isEmpty || !q.locking.isEmpty))

def bindingDiagnostic (state : String) : Diagnostic :=
  ⟨"postgresql." ++ state, match state with
    | "42P01" => "The requested relation is outside the lateral input scope"
    | "42702" => "Multiple exposed attributes match this column"
    | "42712" => "The lateral relation alias duplicates a previous alias"
    | "42P10" => "The lateral column alias list exceeds the output width"
    | _ => "The requested column is absent from the input row"⟩

def lockDiagnostic : Diagnostic :=
  ⟨"postgresql.0A000","A row lock cannot propagate into this query or explicitly target this CTE"⟩

end SQLean.DerivedQuery

namespace SQLean.RoutineContract
open Advanced SelectContract

private def parameterError := invalid "routine_parameter" "SQL routine bodies require numbered PostgreSQL arguments"
private def resultGap := unsupported "routine_return" "The final command needs a single value compatible with the declared scalar result"

private def recordResultGap (caller : PLpgSQL.Caller)
    (last : Option (List OutputColumn)) : Failure :=
  if caller.expectedRecord.any (fun fields => rowAssignment? fields last == some false) then
    invalid "postgresql.42P13" "The final projection cannot be assigned to the caller's record descriptor"
  else if caller.expectedRecord.isNone then
    unsupported "routine_signature" "Supply the caller's anonymous record descriptor"
  else unsupported "routine_record_descriptor" "The result needs an exact caller-supplied record descriptor"

private def queryResultError (result : RoutineResult) (last : Option (List OutputColumn)) : Failure :=
  if (result matches .scalar _ | .setOf _) && !(last.any fun cols => cols.length == 1) then
    invalid "routine_result_arity" "A scalar SQL function needs a final query returning one column"
  else resultGap

private structure CommandCertificate (profile : Profile) (catalog : Catalog) (r : Routine) (q : Advanced.WithBody) where
  output : List OutputColumn
  uses : List Parameter
  valid : CommandValid profile catalog r q output uses

private def scopeGap := unsupported "routine_mutation_scope" "The routine argument and relation namespaces need another binding rule"

private def checkArgumentItems (profile : Profile) (catalog : Catalog) (r : Routine) (readScope target : Scope) (selecting : Bool) :
    (fuel : Nat) → (items : List Advanced.SelectItem) →
    Except Failure ((output : List OutputColumn) × {uses // ArgumentItems profile catalog r readScope target selecting items output uses})
  | _, [] => .ok ⟨[], [], .nil⟩
  | 0, _ :: _ => .error exhausted
  | n + 1, .expression (.pgScalar (.windowed w) es) alias :: rest => do
    if site : selecting then
      if label : ∀ n ∈ alias, n ≠ "" then
        let ⟨c,uses,witness⟩ ← WindowContract.checkFramed profile catalog (parameters r) target readScope (n+1) w es
        let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target selecting n rest
        return ⟨{c with name := alias.getD c.name} :: tail,uses ++ remaining.val,
          .framed site witness label remaining.property⟩
      else throw (invalid "empty_alias" "A projection alias must be nonempty")
    else throw scopeGap
  | n + 1, item :: rest => do
    if site : selecting then
      if WindowContract.extendedTarget item then
        let ⟨c,head⟩ ← WindowContract.checkCompound profile catalog (parameters r) target readScope (n+1) item
        let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target selecting n rest
        return ⟨c :: tail,_,.conditional site head.property remaining.property⟩
      match form : item with
      | .expression (.pgScalar (.appliedWindow (.inline spec)) (call :: operands)) alias =>
        if plain : spec.frame = none then
          if label : ∀ name ∈ alias, name ≠ "" then
            if (WindowContract.stockCall spec call operands).isSome then
              let ⟨c,uses,checked⟩ ← WindowContract.checkStock profile catalog (parameters r)
                readScope (n+1) spec call operands
              let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target selecting n rest
              return ⟨{c with name := alias.getD c.name} :: tail,uses ++ remaining.val,
                form.symm ▸ ArgumentItems.positionalWindow site plain checked label remaining.property⟩
      | .expression (.rowNumber w) alias =>
        if label : ∀ name ∈ alias, name ≠ "" then
          let keys ← WindowContract.checkKeys profile catalog (parameters r) readScope (n+1) (WindowContract.keys w)
          let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target selecting n rest
          return ⟨WindowContract.rowNumberColumn alias :: tail,_,
            form.symm ▸ ArgumentItems.ranking site keys.down label remaining.property⟩
        throw (invalid "empty_alias" "A projection alias must be nonempty")
      | _ => pure ()
    let head ← checkReturningItems (n + 1) profile catalog (parameters r) (itemScope readScope target item) [item]
    let ⟨tail,remaining⟩ ← checkArgumentItems profile catalog r readScope target selecting n rest
    return ⟨head.output ++ tail, head.uses ++ remaining.val, .cons head.valid remaining.property⟩

private def forbiddenWindow (_ : ReturningWindow profile catalog r readScope target items) : Failure :=
  invalid "postgresql.42P20" "Window functions cannot appear in a RETURNING projection"

private def checkMutationTail (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (target : Scope)
    (condition : Option Advanced.Expr) (items : List Advanced.SelectItem) :
    Except Failure ((output : List OutputColumn) × {uses // MutationTail profile catalog r target condition items output uses}) := do
  match h : argumentReadScope r target with
  | none => throw scopeGap
  | some readScope =>
    let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
      fuel profile (parameters r) readScope condition
    if window : items.any WindowContract.direct then
      if let .ok ⟨out,result⟩ := checkArgumentItems profile catalog r readScope target true fuel items then
        throw (forbiddenWindow (ReturningWindow.mk ⟨out,_,result.property⟩ window))
      throw scopeGap
    let ⟨out,result⟩ ← checkArgumentItems profile catalog r readScope target false fuel items
    return ⟨out, _, .checked h predicate.property result.property⟩

private def checkNamedWrite (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (cmd : Advanced.WithBody) : Except Failure (CommandCertificate profile catalog r cmd) := do
  match form : cmd with
  | .insert i =>
    if header : i.headerAllowed then
      if plain : i.onConflict = none then
        let t ← checkTargetScope fuel profile catalog (parameters r) i.table i.alias i.schema
        let writes ← MutationContract.checkInput fuel profile catalog (parameters r) [] (namedScope r) t.scope.output i.columns i.source
        let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope none i.returning
        return ⟨output, t.uses ++ writes.val ++ rest.val, form.symm ▸ CommandValid.namedInsert header plain t.valid writes.property rest.property⟩
      else throw (unsupported "routine_insert_conflict" "The conflict clause needs the routine argument and EXCLUDED namespaces")
    else throw (invalid "postgresql.42601" "DEFAULT VALUES follows the INSERT target directly")
  | .update u =>
    if single : u.fromSource = none then
      let t ← checkTargetScope fuel profile catalog (parameters r) u.table u.alias u.schema
      match binding : argumentReadScope r t.scope with
      | none => throw scopeGap
      | some scope =>
        if nonempty : u.assignments ≠ [] then
          match targets : MutationContract.namedTargets t.scope.output (u.assignments.map Advanced.Assignment.column) with
          | none => throw (invalid "write_targets" "UPDATE targets must be distinct columns of the target relation")
          | some written =>
            let writes ← MutationContract.checkWrites profile catalog (parameters r) [] scope
              (checkExpressionSubquery fuel profile catalog (parameters r)) fuel (u.assignments.map Advanced.Assignment.value) written
            let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope u.whereClause u.returning
            return ⟨output, t.uses ++ writes.val ++ rest.val, form.symm ▸ CommandValid.namedUpdate single t.valid binding nonempty targets writes.property rest.property⟩
        else throw (invalid "empty_assignment" "UPDATE requires at least one assignment")
    else throw scopeGap
  | .delete d =>
    if single : d.usingSource = none then
      let t ← checkTargetScope fuel profile catalog (parameters r) d.table d.alias d.schema
      let ⟨output, rest⟩ ← checkMutationTail fuel profile catalog r t.scope d.whereClause d.returning
      return ⟨output, t.uses ++ rest.val, form.symm ▸ CommandValid.namedDelete single t.valid rest.property⟩
    else throw scopeGap
  | _ => throw (unsupported "routine_mutation_arguments" "This command requires more SQL routine argument binding rules")

/-- A leading range function cannot see its own future output alias.
Resolve the first argument only. Later arguments and nested queries may
have prior errors or separate namespaces. -/
private def fromArgumentError (r : Routine) (src : Option Advanced.From) (err : Failure) : Failure := Id.run do
  let .unsupported diagnostic := err | return err
  if diagnostic.code != "table_function_outer_scope" then return err
  let first := match bindFromArguments r src with
    | some (.functionTable _ [e]) | some (.rangeFunction e ..) => some e
    | _ => none
  let some (.call _ (.column owner n none :: _)) := first | return err
  if !(inputArgs r).all (fun a => (routineType a.type).isSome) then return err
  match owner with
  | none =>
    if (inputArgs r).any (·.name == some n) then return err
    return invalid "postgresql.42703" s!"No visible source column or SQL routine argument named '{n}'"
  | some rel =>
    if rel == r.name || (inputArgs r).any (·.name == some rel) then return err
    return invalid "postgresql.42P01" s!"No source named '{rel}' is visible in the first FROM argument"

private def checkCommand (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (cmd : Advanced.WithBody) : Except Failure (CommandCertificate profile catalog r cmd) := do
  match eq : cmd with
  | .query q =>
    if positional : (inputArgs r).all (·.name.isNone) then
      if AggregateContract.handles q then
        if let .ok a := AggregateContract.analyze profile catalog (parameters r) fuel q then
          return ⟨_,_,eq.symm ▸ CommandValid.aggregate positional a.proof⟩
    if SetReturningContract.handles q then
      match shape : q with
      | ⟨.select ⟨items,src,cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        if r.arguments.any (·.name.isSome) then
          let source ← (checkSource fuel profile catalog (parameters r) [] (bindFromArguments r src)).mapError
            (fromArgumentError r src)
          match bound : argumentReadScope r source.scope with
          | some scope =>
            if present : items.any SetReturningContract.direct then
              if names : items.all (fun i => match i with | .all .. => false | _ => true) = true then
                let cols ← SetReturningContract.checkItems profile catalog (parameters r) [] scope fuel items
                let cond ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
                  fuel profile (parameters r) scope cond
                return ⟨_,_,eq.symm ▸ shape.symm ▸ CommandValid.argumentSets (src := src) source.valid bound present cols.valid names cond.property⟩
          | none => pure ()
      | _ => pure ()
      let head ← SetReturningContract.analyze fuel profile catalog (parameters r) [] q
      return ⟨head.output, head.uses, eq.symm ▸ .projectSet head.valid⟩
    if r.arguments.any (·.name.isSome) || WindowContract.handles q then
      match shape : q with
      | ⟨.select ⟨items,src,filterExpr,[],none,false,[]⟩,[],false,[],limit,offset,[],offsetFirst⟩ =>
        let source ← (checkSource fuel profile catalog (parameters r) [] (bindFromArguments r src)).mapError
          (fromArgumentError r src)
        match bound : argumentReadScope r source.scope with
        | some readScope =>
          if nonempty : items ≠ [] then
            let ⟨out,projection⟩ ← checkArgumentItems profile catalog r readScope source.scope true fuel items
            let predicate ← checkPredicateCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
              fuel profile (parameters r) readScope filterExpr
            -- Preserve the empty row namespace, including for shadowed
            -- names. The binder resolves only SQL routine parameters.
            let page := checkPaginationCore _ [] (checkExpressionSubquery fuel profile catalog (parameters r))
              fuel profile (parameters r)
            let lim ← (page (limit.map (bindPagination r source.scope))).mapError (fun _ => scopeGap)
            let off ← (page (offset.map (bindPagination r source.scope))).mapError (fun _ => scopeGap)
            return ⟨out, _, eq.symm ▸ shape.symm ▸ CommandValid.arguments (src := src) (offsetFirst := offsetFirst)
              source.valid bound nonempty projection.property predicate.property lim.property off.property⟩
        | none => pure ()
      | _ => pure ()
    if positional : (inputArgs r).all (·.name.isNone) then
      match checkTopLevelQuery fuel profile catalog (parameters r) q with
      | .ok head => return ⟨head.output,head.uses,eq.symm ▸ .query head.valid⟩
      | .error err =>
        if let .unsupported diagnostic := err then
          if DerivedQuery.applies diagnostic.code q then
            match DerivedQuery.check? fuel profile catalog (parameters r) q with
            | some (.typed out uses _ proof) => return ⟨out,uses,eq.symm ▸ .derived positional proof⟩
            | some (.forbidden ..) => throw (.invalid DerivedQuery.lockDiagnostic)
            | some (.binding _ state _) => throw (.invalid (DerivedQuery.bindingDiagnostic state))
            | none => pure ()
        throw err
    let head ← checkExpressionSubquery fuel profile catalog (parameters r) [] q
    return ⟨head.output, head.uses, eq.symm ▸ .query head.valid⟩
  | .insert _ | .update _ | .delete _ =>
    if returningUsesWindow cmd then
      return ← checkNamedWrite fuel profile catalog r cmd
    if positional : r.arguments.all (fun a => a.name.isNone) then
      let head ← WithContract.analyze fuel profile catalog (parameters r) [] cmd
      return ⟨head.output, head.uses, .mutation (by simp [eq]) positional head.valid⟩
    else checkNamedWrite fuel profile catalog r cmd

def checkQueries (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) :
    (qs : List Advanced.WithBody) → Except Failure {last // QueriesValid profile catalog r qs last}
  | [] => pure ⟨none, .nil⟩
  | q :: qs => do
    let head ← checkCommand fuel profile catalog r q
    if numbered : nativeUses head.uses then
      let tail ← checkQueries fuel profile catalog r qs
      pure ⟨_, .cons head.valid numbered tail.property⟩
    else throw parameterError

/-! A missing signature alone is inconclusive. The following refutations
also require a closed pair of built-in types with no stock PG16 operation.
They apply after invocation binding, header validation and all defaults. -/
namespace FirstFailure

inductive Issue where
  | addition | ambiguousAddition | minimum | maximum | order | equality | assignment
  deriving BEq

def Issue.tag : Issue → String
  | .addition => "operator+" | .ambiguousAddition => "operator+ ambiguity"
  | .minimum => "min" | .maximum => "max" | .order => "ordering"
  | .equality => "equality" | .assignment => "result-assignment"

def Issue.state : Issue → String
  | .assignment => "42P13" | .ambiguousAddition => "42725" | _ => "42883"

def Issue.failure (issue : Issue) : Failure :=
  invalid ("postgresql." ++ issue.state)
    (if issue == .ambiguousAddition then "Multiple PostgreSQL addition operators match the SQL invocation"
     else "The SQL invocation has no applicable PostgreSQL " ++ issue.tag ++ " for these concrete types")

/-- Visit the innermost left-hand addition before subsequent terms.
In LEAST(p, MIN(x)) and GREATEST(p, MAX(x)), type both p and x before
refuting the inner aggregate. Its failure precedes the outer comparison. -/
def operation? : Advanced.Expr → Option (Issue × Advanced.Expr × Advanced.Expr)
  | .array (.binary .add x y :: _)
  | .binary .add (.binary .add x y) _
  | .binary .add x y => some (.addition, x, y)
  | .least [x, .aggregate .min y false] => some (.minimum, x, y)
  | .aggregate .min x false => some (.minimum, x, x)
  | .greatest [x, .aggregate .max y false] => some (.maximum, x, y)
  | .aggregate .max x false => some (.maximum, x, x)
  | .least [x,y] | .greatest [x,y] => some (.order, x, y)
  | .distinctFrom x y _ => some (.equality, x, y)
  | _ => none

private def additions (x y : ScalarType) : List FunctionOverload :=
  (exactOperatorCatalog "+").filter (fun op => match op.inputs with
    | [a,b] => implicitCast x a && implicitCast y b
    | _ => false)

/-- The initial catalog has no polymorphic + operator. Restrict negative
lookup to concrete operand pairs with known implicit-cast destinations.
In particular, date + integer and interval + interval are legal. -/
private def noAddition (x y : ScalarType) : Bool :=
  let closed := (x == y && [ScalarType.date,.timestamp [],.timestampTZ []].contains x) ||
    ([ScalarType.bool,.text,.varchar [],.uuid,.json,.jsonb,.bytea].contains x && (x == y || y == .int32)) ||
    -- Range union exists for matching ranges. An integer offset is a
    -- different signature even for int4range.
    ((x.singleRange?.isSome || [ScalarType.time [],.interval [],.timestamp [],.timestampTZ []].contains x) &&
      y == .int32) ||
    ((x.isArray || [ScalarType.name,.char [],.bit [],.varbit [],.timeTZ []].contains x) &&
      (x == y || y == .int32))
  closed && (additions x y).isEmpty

def missing (issue : Issue) (l r : ScalarInput) : Bool :=
  match l, r with
  | .known a, .known b =>
    let x := a.base.unmodified
    let y := b.base.unmodified
    match issue with
    | .addition =>
      noAddition x y && (binarySignature .add (some a) (some b)).isNone
    | .minimum =>
      -- Built-in ranges and multiranges are ordered but have no MIN overload.
      ([ScalarType.bool,.json,.jsonb,.uuid,.bytea,.bit [],.varbit []].contains y || y.singleRange?.isSome) &&
        (aggregateSignature .min b.base).isNone
    | .maximum =>
      -- Neither Boolean nor JSON has a stock MAX overload or implicit route to one.
      (y == .bool || y == .json) && (aggregateSignature .max b.base).isNone
    | .order => x == .json && y == .json && (extremumSignature [l,r]).isNone
    | .equality => x == .json && y == .json && (distinctSignature l r).isNone
    | .assignment | .ambiguousAddition => false
  | _, _ => false

/-- TIME + TIME admits both (time, interval) and (interval, time).
The two best candidates each have one exact position. A failed lookup
alone would not distinguish this ambiguity from an absent signature. -/
def refusal? (issue : Issue) (l r : ScalarInput) : Option Issue := do
  if missing issue l r then return issue
  guard (issue == .addition)
  let x := (← l.base).unmodified
  let y := (← r.base).unmodified
  guard (x == .time [] && y == .time [])
  let viable := additions x y
  guard (viable.any (·.inputs == [.time [],.interval []]) &&
    viable.any (·.inputs == [.interval [],.time []]) && (resolveOverload viable [l,r]).isNone)
  return .ambiguousAddition

/-- Check a positional OUT result after a successful command analysis. Do
not infer a missing assignment cast from a failed positive profile check. -/
def badAssignment (r : Routine) (last : Option (List OutputColumn)) : Bool :=
  match outputColumns? r, last with
  | some [d,e], some [a,b] =>
    r.result == .procedure && a.type.base == d.type.base && b.type.base == .int32 &&
    ([ScalarType.bool,.date,.json,.jsonb,.uuid,.bytea,.time [],.interval [],.timestamp [],.timestampTZ [],.timeTZ [],.bit [],.varbit []].contains
      e.type.base.unmodified || e.type.base.singleRange?.isSome || e.type.base.isArray) &&
    !sqlResultAssignable b.type.base e.type.base && !bodyOutputFits r last
  | _, _ => false

/-- A sequence of one-column SELECTs, with no command after the final
projection that could supply a different result or require a row descriptor. -/
def scalarProjection : Advanced.WithBody → Bool
  | .query ⟨.select ⟨[.expression _ _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => true
  | _ => false

/-- Stock SQL-function assignment has neither Boolean-to-number coercion
nor implicit singleton array construction. The first check deliberately
excludes explicit casts such as bool::int4. Require a known closed pair
and a concrete scalar result before claiming a missing assignment. -/
def badScalarAssignment (r : Routine) (last : Option (List OutputColumn)) : Bool :=
  match r.result, last with
  | .scalar ty, some [column] =>
    let source := column.type.base.unmodified
    (outputArgs r).isEmpty && !bodyOutputFits r last &&
    (routineType ty).any (fun dest =>
      let target := dest.unmodified
      !sqlResultAssignable source target &&
      ((source == .bool && [ScalarType.int32,.int64,.numeric []].contains target) ||
       (target == .array source &&
         [ScalarType.bool,.int32,.int64,.numeric [],.text,.date,.json].contains source)))
  | _, _ => false

inductive Refuted (p : Profile) (catalog : Catalog) (r : Routine) : Issue → Prop where
  | application
      (shape : r.body = .quoted [.query ⟨.select ⟨[.expression e none],src,none,[],none,false,[]⟩,
        [],false,[],lim,none,[],false⟩])
      (page : lim.isNone || lim == some (1 : Advanced.Expr))
      (operation : operation? e = some (op, l, right))
      (source : SourceValid p catalog (parameters r) [] src target sourceUses)
      (bound : argumentReadScope r target = some scope)
      (lhs : ExprValidCore NoSubqueries (parameters r) [] scope l a us)
      (leftCollation : ExprCollationValidCore NoSubqueries p (parameters r) [] scope l a d)
      (rhs : ExprValidCore NoSubqueries (parameters r) [] scope right b vs)
      (rightCollation : ExprCollationValidCore NoSubqueries p (parameters r) [] scope right b c)
      (numbered : nativeUses (sourceUses ++ us ++ vs) = true)
      (refusal : refusal? op (scalarInput l a) (scalarInput right b) = some issue) :
      Refuted p catalog r issue
  | assignment (shape : r.body = .quoted [.query q])
      (typed : QueriesValid p catalog r [.query q] last)
      (mismatch : badAssignment r last = true) : Refuted p catalog r .assignment
  | scalarAssignment (shape : r.body = .quoted qs)
      (simple : qs.all scalarProjection = true)
      (typed : QueriesValid p catalog r qs last)
      (mismatch : badScalarAssignment r last = true) : Refuted p catalog r .assignment

structure Witness (p : Profile) (catalog : Catalog) (r : Routine) where
  issue : Issue
  refuted : Refuted p catalog r issue

private def diagnoseOperation (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    Option (Witness p catalog r) := do
  match shape : r.body with
  | .quoted [.query ⟨.select ⟨[.expression e none],src,none,[],none,false,[]⟩,[],false,[],lim,none,[],false⟩] =>
    if page : lim.isNone || lim == some (1 : Advanced.Expr) then
      match op : operation? e with
      | some (issue,l,b) =>
        let source ← (checkSource fuel p catalog (parameters r) [] src).toOption
        match bound : argumentReadScope r source.scope with
        | some scope =>
          let child := checkCompleteExprCore NoSubqueries [] noSubqueryChecker fuel p (parameters r) scope
          let left ← (child l).toOption
          let right ← (child b).toOption
          if numbered : nativeUses (source.uses ++ left.uses ++ right.uses) then
            match why : refusal? issue (scalarInput l left.type) (scalarInput b right.type) with
            | some reason =>
              return ⟨reason,.application shape page op source.valid bound left.valid left.collationValid
                right.valid right.collationValid numbered why⟩
            | none => none
          none
        | none => none
      | none => none
    else none
  | .quoted [.query q] =>
    let commands ← (checkQueries fuel p catalog r [.query q]).toOption
    if mismatch : badAssignment r commands.val then
      return ⟨.assignment,.assignment shape commands.property mismatch⟩
    none
  | _ => none

def diagnose (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    Option (Witness p catalog r) := do
  if let some prior := diagnoseOperation fuel p catalog r then return prior
  match shape : r.body with
  | .quoted qs =>
    if simple : qs.all scalarProjection then
      let commands ← (checkQueries fuel p catalog r qs).toOption
      if mismatch : badScalarAssignment r commands.val then
        return ⟨.assignment,.scalarAssignment shape simple commands.property mismatch⟩
    none
  | _ => none

end FirstFailure

private structure AnalyzedCommand (profile : Profile) (catalog : Catalog) (r : Routine)
    (caller : PLpgSQL.Caller) (atomic : Bool) (c : RoutineCommand) where
  columns : List OutputColumn
  uses : List Parameter
  valid : GeneralCommand profile catalog r caller atomic c columns uses

/-- A successful ordinary SQL analysis gives SQL columns their native
precedence. A failed lookup may still be an in-scope named routine parameter. -/
private def scopeFailure (r : Routine) (e : Failure) : Failure :=
  if !(inputArgs r).any (·.name.isSome) then e else match e with
    | .invalid _ => unsupported "routine_command_arguments" "The command may reference a named SQL routine argument"
    | _ => e

private structure MergeAnalysis (p : Profile) (catalog : Catalog) (r : Routine) (m : Merge) where
  output : List OutputColumn
  uses : List Parameter
  valid : MergeValid p catalog r m output uses

private def checkMerge (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) (m : Merge) :
    Except Failure (MergeAnalysis p catalog r m) := do
  let analyze := MutationContract.analyzeIn fuel p catalog (parameters r) []
  match analyze (.merge m) with
  | .ok result => return ⟨result.output,result.uses,.ordinary result.valid⟩
  | .error e =>
    unless (inputArgs r).any (·.name.isSome) do throw e
    let .ok left := checkTargetScope fuel p catalog (parameters r) m.table m.alias m.schema
      | throw (scopeFailure r e)
    let .ok right := checkSource fuel p catalog (parameters r) [] (some m.source)
      | throw (scopeFailure r e)
    match names : argumentReadScope r (left.scope ++ right.scope) with
    | none => throw (scopeFailure r e)
    | some _ =>
      let bound := bindMerge r left.scope right.scope m
      if bound == m then throw (scopeFailure r e)
      let child ← (analyze (.merge bound)).mapError (scopeFailure r)
      return ⟨child.output,child.uses,.arguments left.valid right.valid names child.valid⟩

private def checkExplainedChild (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    (cmd : ExplainChild) → Except Failure {uses // ExplainedChild p catalog r cmd uses}
  | .mutationTree tree => do
    if noneDeclared : parameters r = [] then
      let cert ← MutationTreeContract.check p catalog [] tree fuel
      return ⟨[],.written noneDeclared cert.valid⟩
    let cert ← (MutationTreeContract.check p catalog (parameters r) tree fuel).mapError (scopeFailure r)
    match lowered : MutationTreeContract.ordinary tree with
    | some cmd =>
      let body ← (MutationContract.analyzeIn fuel p catalog (parameters r) [] cmd).mapError (scopeFailure r)
      if shape : body.output = cert.output then return ⟨body.uses,.writtenParameters lowered cert.valid (shape ▸ body.valid)⟩
      else throw (unsupported "routine_mutation_descriptor" "Routine mutation output witnesses differ")
    | _ => throw (unsupported "routine_mutation_parameters" "The mutation needs a routine argument binding derivation")
  | .insert i => do
    let c ← checkCommand fuel p catalog r (.insert i)
    return ⟨c.uses,.insert c.valid⟩
  | .update u => do
    let c ← checkCommand fuel p catalog r (.update u)
    return ⟨c.uses,.update c.valid⟩
  | .delete d => do
    let c ← checkCommand fuel p catalog r (.delete d)
    return ⟨c.uses,.delete c.valid⟩
  | .merge m => do
    let c ← checkMerge fuel p catalog r m
    return ⟨c.uses,.merge c.valid⟩
  | .withStatement w => do
    let c ← (WithContract.check p catalog (parameters r) w fuel).mapError (scopeFailure r)
    return ⟨c.uses,.writableWith c.valid⟩
  | .declare d => do
    let c ← (CursorContract.checkDefinition p catalog (parameters r) d fuel).mapError (scopeFailure r)
    return ⟨[],.declare c.property⟩
  | .materialization (.refresh _ ns n _) =>
    if name : CursorContract.nameValid n && ns.all CursorContract.nameValid then pure ⟨[],.refresh name⟩
    else .error (unsupported "routine_explain_relation" "The materialized view name needs a representable identifier")
  | .execute .. | .executeInto _ | .queryInto _ | .selectInto .. | .materialization (.create ..) =>
    .error (unsupported "routine_explain_session" "EXPLAIN of this command needs the invocation-time session catalog")

private def checkExplainOptions (opts : List ExplainOption) : Except Failure (PLift (ExplainContract.OptionsValid opts)) :=
  if h : ExplainContract.OptionsValid opts then .ok ⟨h⟩ else
    .error (invalid ("postgresql." ++ (explainOptionError opts).getD "22023") "Invalid EXPLAIN options at SQL routine invocation")

private def checkGeneralCommand (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (caller : PLpgSQL.Caller) (atomic : Bool) : (cmd : RoutineCommand) → Except Failure (AnalyzedCommand profile catalog r caller atomic cmd)
  | .intermediateReturn expr => do
    if h : atomic = true then
      let checkChild := checkExpressionSubquery fuel profile catalog (parameters r)
      let t ← checkCompleteExprCore _ [] checkChild fuel profile (parameters r) (namedScope r) expr
      return ⟨_,t.uses,.intermediateReturn h t.valid t.collationValid⟩
    throw (invalid "postgresql.42601" "A bare RETURN requires a SQL-standard function body")
  | .ordinary cmd => do
    let v ← checkCommand fuel profile catalog r cmd
    return ⟨v.output, v.uses, .ordinary v.valid⟩
  | .merge m => do
    let v ← checkMerge fuel profile catalog r m
    return ⟨v.output,v.uses,.merge v.valid⟩
  | .withStatement w => do
    let v ← (WithContract.check profile catalog (parameters r) w fuel).mapError (scopeFailure r)
    return ⟨v.output,v.uses,.writableWith v.valid⟩
  | .explain opts q => do
    let child ← checkCommand fuel profile catalog r (.query q)
    if quoted : atomic = false then
      let options ← checkExplainOptions opts
      return ⟨[], child.uses, .explain quoted options.down child.valid⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .explainCommand opts cmd => do
    let child ← checkExplainedChild fuel profile catalog r cmd
    if quoted : atomic = false then
      let options ← checkExplainOptions opts
      return ⟨[], child.val, .explainCommand quoted options.down child.property⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .utility (.notify channel msg) => do
    if quoted : atomic = false then
      let v ← (UtilityContract.check (.notify channel msg)).mapError (fun detail => invalid "routine_notify" detail)
      return ⟨[], [], .notify quoted v.valid⟩
    throw (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
  | .transaction _ =>
    .error (invalid "postgresql.0A000" (if atomic then "Transaction commands are prohibited in an unquoted SQL routine body"
      else "PostgreSQL refuses a transaction command at SQL routine invocation"))
  | .procedureCall cmd => do
    if let some fault := CallContract.ArgumentAnalysis.check? (fun _ => r.arguments.isEmpty) cmd.arguments then
      throw (.invalid fault.val.diagnostic)
    match supplied : caller.registry with
    | none => throw (unsupported "call_environment" "SQL CALL requires a routine registry")
    | some reg =>
      if concrete : reg.concrete = true then
        if arity : cmd.arguments.length ≤ 100 then
          let child := checkExpressionSubquery fuel profile catalog (parameters r)
          let values ← checkExprListCore _ [] child fuel (parameters r) (namedScope r) cmd.arguments
          let effects ← checkCollationListCore _ [] child fuel profile (parameters r) (namedScope r) cmd.arguments
          let ⟨callee,binding⟩ ← (CallContract.resolve reg cmd (scalarInputs cmd.arguments values.types)).mapError fun
            | .invalid d => if d.code == "call_missing" then invalid "postgresql.42883" d.message else .invalid d
            | f => f
          match proc : callee.result with
          | .procedure =>
            if quoted : atomic = false then
              if noOutput : outputArgs callee = [] then
                if same : effects.types = values.types then
                  return ⟨[],values.uses,.call quoted supplied concrete arity values.valid (same ▸ effects.valid) binding proc noOutput⟩
                throw (unsupported "routine_call_collation" "CALL argument type and collation witnesses differ")
              throw (invalid "postgresql.0A000" "SQL routines cannot call a procedure with output parameters")
            throw (invalid "postgresql.0A000" "CALL is prohibited in an unquoted SQL routine body")
          | _ => throw (invalid "postgresql.42809" "CALL requires a procedure")
        throw (invalid "postgresql.54023" "CALL accepts at most 100 argument positions")
      throw (unsupported "call_registry" "SQL CALL requires a concrete signature inventory")
  | .cursor (.declare d) => do
    let c ← (CursorContract.checkDefinition profile catalog (parameters r) d fuel).mapError (scopeFailure r)
    if quoted : atomic = false then return ⟨[],[],.declareCursor quoted c.property⟩
    throw (invalid "postgresql.0A000" "DECLARE is prohibited in an unquoted SQL routine body")
  | .queryInto c => do
    if c.innerInto.isSome then throw (invalid "postgresql.42601" "The defining SELECT contains another INTO")
    discard <| checkCommand fuel profile catalog r (.query c.query)
    if atomic then throw (invalid "postgresql.0A000" "CREATE TABLE AS is prohibited in an unquoted SQL routine")
    throw (unsupported "routine_utility_execution" "The destination needs its execution-time relation and storage state")
  | .materialization (.create _ _ _ _ _ q _) => do
    discard <| checkCommand fuel profile catalog r (.query q)
    if atomic then throw (invalid "postgresql.0A000" "CREATE AS is prohibited in an unquoted SQL routine")
    throw (unsupported "routine_utility_execution" "The destination needs its execution-time relation and storage state")
  | .maintenance cmd => do
    if quoted : atomic = false then
      let cert ← MaintenanceContract.check caller.privileges .active cmd fuel
      return ⟨[],[],.maintenance quoted cert⟩
    throw (invalid "postgresql.0A000" "Maintenance is prohibited in an unquoted SQL routine")
  | .role _ | .privileges _ | .replication _ | .cursor _ | .materialization (.refresh ..)
  | .utility _ | .truncate _ | .transactionControl _ | .guc _ | .createTable _ | .alterTable .. | .dropTable .. =>
    if atomic then .error (invalid "postgresql.0A000" "Utility statements are prohibited in an unquoted SQL routine body")
    else .error (unsupported "routine_utility_execution" "The quoted SQL utility needs catalog or result rules for execution")

private def checkGeneralCommands (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) (atomic : Bool) :
    (cs : List RoutineCommand) → Except Failure {last // GeneralCommands profile catalog r caller atomic cs last}
  | [] => pure ⟨none,.nil⟩
  | c :: cs => do
    let v ← checkGeneralCommand fuel profile catalog r caller atomic c
    if numbered : nativeUses v.uses then
      let rest ← checkGeneralCommands fuel profile catalog r caller atomic cs
      return ⟨_,.cons v.valid numbered rest.property⟩
    else throw parameterError

private def checkReturn (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine)
    (expr : Advanced.Expr) : Except Failure (PLift (ReturnValid profile catalog r expr)) := do
  let child := checkExpressionSubquery fuel profile catalog (parameters r)
  let value ← checkCompleteExprCore _ [] child fuel profile (parameters r) (namedScope r) expr
  if numbered : nativeUses value.uses then
    if result : bodyExprFits r value.type then
      pure ⟨.expression value.valid value.collationValid numbered result⟩
    else throw resultGap
  else throw parameterError

private def checkTableInvocations (fuel : Nat) (p : Profile) (catalog : Catalog) :
    (cs : List Advanced.Statement) → Except Failure (PLift (TableInvocations p catalog cs))
  | [] => pure ⟨.nil⟩
  | cmd :: more => do
    let created ← (DDLContract.check p catalog [] cmd fuel).mapError fun
      | .invalid d =>
        if d.code == "ddl_duplicate_table" then
          invalid "postgresql.42P07" "The relation already exists when the SQL body runs"
        else if d.code == "ddl_missing_table" then invalid "postgresql.42P01" d.message
        else if d.code == "ddl_duplicate_column" then invalid "postgresql.42701" d.message
        else if d.code == "ddl_missing_column" then invalid "postgresql.42703" d.message
        else if d.code == "ddl_definition" && (match cmd with
            | .createTable c => !(c.columns.map Advanced.Column.name).Nodup
            | _ => false) then
          invalid "postgresql.42701" "The SQL body declares the same column twice"
        else unsupported "routine_utility_execution" "The table needs additional column or namespace rules"
      | other => other
    let tail ← checkTableInvocations fuel p created.outputCatalog more
    return ⟨.cons created tail.down⟩

private def oversizedApplication? (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    Option (PLift (OversizedApplication p catalog r)) := do
  match form : functionReturn? r.body with
  | some ([_],args) =>
    if size : args.length > 100 then
      let child := checkExpressionSubquery fuel p catalog (parameters r)
      let typed ← (checkExprListCore _ [] child fuel (parameters r) (namedScope r) args).toOption
      let effects ← (checkCollationListCore _ [] child fuel p (parameters r) (namedScope r) args).toOption
      if same : effects.types = typed.types then
        if numbered : nativeUses typed.uses then return ⟨.call form size typed.valid (same ▸ effects.valid) numbered⟩
    none
  | _ => none

private def namedResultFailure (fields : List OutputColumn) (last : Option (List OutputColumn)) : Failure :=
  if rowAssignment? fields last == some false then
    invalid "postgresql.42P13" "The final query has the wrong width or lacks an assignment cast to the declared row type"
  else unsupported "routine_composite_descriptor" "The query output must match the named row type by position"

private def checkBody (fuel : Nat) (profile : Profile) (catalog : Catalog) (r : Routine) (caller : PLpgSQL.Caller) :
    Except Failure (PLift (BodyValidIn profile catalog r caller r.body)) := do
  if (oversizedApplication? fuel profile catalog r).isSome then
    throw (invalid "postgresql.54023" "An ordinary function call accepts at most 100 supplied arguments")
  match h : outputRowQuery? r with
  | none => pure ()
  | some q =>
    let row ← checkCommand fuel profile catalog r (.query q)
    if numbered : nativeUses row.uses then
      match fits : outputRowFits? r row.output with
      | some true => return ⟨.outputRow h row.valid numbered fits⟩
      | some false => throw (invalid "postgresql.42804"
          "At invocation the returned record has different field types or arity from the OUT descriptor")
      | none => throw (unsupported "record_value" "A returned record needs a corresponding output descriptor")
    else throw parameterError
  match shape : functionReturn? r.body, supplied : caller.registry with
  | some (names,args), some reg =>
    if (CallContract.functionCall? reg names args).isSome then
      let child := checkExpressionSubquery fuel profile catalog (parameters r)
      let values ← checkExprListCore _ [] child fuel (parameters r) (namedScope r) args
      let effects ← checkCollationListCore _ [] child fuel profile (parameters r) (namedScope r) args
      let ⟨callee,binding⟩ ← CallContract.resolveFunction reg names args (scalarInputs args values.types)
      match result : callee.result, scalar : r.result with
      | .procedure, _ => throw (invalid "postgresql.42809" "A procedure requires CALL")
      | .scalar declared, .scalar _ =>
        match oid : routineType declared with
        | some t =>
          if numbered : nativeUses values.uses then
            if same : effects.types = values.types then
              if fits : bodyExprFits r (some ⟨t.unmodified,true⟩) then
                return ⟨.registeredReturn shape supplied values.valid (same ▸ effects.valid) numbered binding result oid scalar fits⟩
          throw resultGap
        | none => throw resultGap
      | _, _ => throw (unsupported "function_result" "This SQL return requires a scalar function result")
    else if CallContract.hasVisibleFunctionName reg names then
      throw (unsupported "function_binding" "Visible candidates require additional function argument binding rules")
  | _, _ => pure ()
  match eq : r.body with
  | .atomicCommands qs none =>
    let cs ← checkGeneralCommands fuel profile catalog r caller true qs
    if result : bodyOutputFits r cs.val then return ⟨eq.symm ▸ .atomicCommands cs.property result⟩
    else throw (queryResultError r.result cs.val)
  | .atomicCommands qs (some e) =>
    let cs ← checkGeneralCommands fuel profile catalog r caller true qs
    return ⟨eq.symm ▸ .atomicCommandsReturn cs.property (← checkReturn fuel profile catalog r e).down⟩
  | .quotedCommands qs =>
    if plan : tablePlan qs then
      if closed : closedTableCatalog catalog caller then
        let queries ← checkGeneralCommands fuel profile catalog r caller false (plannedQueries qs)
        let output := tablePlanResult qs queries.val
        if fits : bodyOutputFitsAt catalog r caller output then
          let steps ← checkTableInvocations fuel profile (publicTables catalog) (tableCommands qs)
          return ⟨eq.symm ▸ .quotedTables closed plan queries.property fits steps.down⟩
        else throw (queryResultError r.result output)
    let cs ← checkGeneralCommands fuel profile catalog r caller false qs
    if result : bodyOutputFitsAt catalog r caller cs.val then return ⟨eq.symm ▸ .quotedCommands cs.property result⟩
    else if anonymousSqlRecord r then throw (recordResultGap caller cs.val)
    else if let some fields := namedSqlRow? catalog caller r then throw (namedResultFailure fields cs.val)
    else throw (queryResultError r.result cs.val)
  | .directReturn e =>
    let ret ← checkReturn fuel profile catalog r e
    return ⟨eq.symm ▸ .direct ret.down⟩
  | .atomic qs none =>
    let commands ← checkQueries fuel profile catalog r qs
    if result : bodyOutputFits r commands.val then return ⟨eq.symm ▸ .atomicQuery commands.property result⟩
    else throw (queryResultError r.result commands.val)
  | .atomic qs (some e) =>
    let commands ← checkQueries fuel profile catalog r qs
    let ret ← checkReturn fuel profile catalog r e
    return ⟨eq.symm ▸ .atomicReturn commands.property ret.down⟩
  | .quoted qs =>
    let commands ← checkQueries fuel profile catalog r qs
    if result : bodyOutputFitsAt catalog r caller commands.val then return ⟨eq.symm ▸ .quoted commands.property result⟩
    else if anonymousSqlRecord r then throw (recordResultGap caller commands.val)
    else if let some fields := namedSqlRow? catalog caller r then throw (namedResultFailure fields commands.val)
    else throw (queryResultError r.result commands.val)
  | .plpgsql block =>
    match signature : plContext? r catalog caller with
    | none => throw (unsupported "routine_plpgsql_arguments" "The argument declarations require additional PL/pgSQL binding rules")
    | some ctx =>
      let typed ← PLpgSQL.checkCompiled profile ctx fuel ctx.entryLocals block
      if returns : !ctx.needsReturn || PLpgSQL.alwaysReturns block then
        have noFall : ctx.needsReturn = true → ¬ PLpgSQL.FallsThrough block := by
          intro scalar path
          simp_all [path.noReturn]
        return ⟨eq.symm ▸ .plpgsql signature typed.down noFall⟩
      else
        if entry : ctx.canReadDiagnostics = false then
          if let some h := PLpgSQL.selectedExit? block.core then
            return ⟨eq.symm ▸ .plpgsqlCaught signature typed.down entry h.down⟩
        throw (unsupported "routine_plpgsql_fallthrough" "The function can reach its end without an explicit scalar RETURN")

private def checkProperties (r : Routine) : Except Failure (PLift (bodyAccessSupported r = true)) := do
  match variadicElement r with
  | .error .order => throw (invalid "postgresql.42P13" "VARIADIC must be the final input of a function or the final parameter of a procedure")
  | .error .nonArray => throw (invalid "postgresql.42P13" "A VARIADIC parameter needs an array type")
  | .error .unsupported => throw (unsupported "routine_variadic_type" "VARIADIC needs a recognized concrete PostgreSQL array type")
  | .ok _ => pure ()
  match functionBehavior r with
  | .error .procedure => throw (invalid "postgresql.42P13" "This function attribute is prohibited in a procedure declaration")
  | .error .duplicate => throw (invalid "postgresql.42601" "Conflicting or redundant function options")
  | .error .invalidEstimate => throw (invalid "postgresql.22023" "COST and ROWS must be positive, and ROWS requires a set result")
  | .error .invalidParallel => throw (invalid "postgresql.42601" "Invalid parallel safety value")
  | .error .unsupported => throw (unsupported "routine_property" "Function property outside the CREATE profile")
  | .ok _ => pure ()
  if access : bodyAccessSupported r then return ⟨access⟩
  else throw (unsupported "nonvolatile_function_body" "This nonvolatile function needs additional read-only execution rules")

def signatureFailure : SignatureError → Failure
  | .missingTable => invalid "postgresql.42P01" "Routine %TYPE relation is absent from the supplied visible catalog"
  | .missingColumn => invalid "postgresql.42703" "Routine %TYPE column is absent from its relation"
  | .ambiguous => unsupported "routine_signature_catalog" "Supply unique relation and column identities"
  | .type => unsupported "routine_signature_type" "Routine signature requires a resolved type OID and a checked type modifier"
  | .setArgument => invalid "postgresql.42P13" "A routine argument or RETURNS TABLE column cannot be SETOF"
  | .anchorArity => invalid "postgresql.42601" "A %TYPE name requires a relation and column, with optional schema and database"
  | .shape => unsupported "routine_signature_reference" "Invalid routine signature type-reference position"

def checkDefaults (fuel : Nat) (p : Profile) (catalog : Catalog) (r : Routine) :
    (ds : List (Nat × Advanced.Expr)) → Except Failure (PLift (DefaultsValid p catalog r ds))
  | [] => pure ⟨.nil⟩
  | (i,e) :: rest => do
    match arg : r.arguments[i]? with
    | none => throw (invalid "routine.defaults" "Default argument index outside the declared signature")
    | some a =>
      match binding : routineType a.type with
      | none => throw (unsupported "routine.default_type" "The declared default target type needs a catalog binding")
      | some target =>
        if allowed : defaultOperand e = true then
          let checkChild := checkExpressionSubquery fuel p catalog []
          let t ← checkCompleteExprCore _ [] checkChild fuel p [] .empty e
          if used : t.uses = [] then
            if coercion : defaultAssignable e t.type target = true then
              return ⟨.cons arg allowed binding (used ▸ t.valid) t.collationValid coercion
                (← checkDefaults fuel p catalog r rest).down⟩
          if let .literal (.text s) := e then
            if let .refused code := defaultLiteralInput s target then
              throw (invalid ("postgresql." ++ code) "Invalid literal input for the parameter default")
          if (e matches .literal (.bool _)) && (target matches .smallInt | .int32 | .int64) then
            throw (invalid "postgresql.42804" "A Boolean default cannot be assigned to an integer parameter")
          throw (unsupported "routine.default_coercion" "This parameter default requires another assignment or literal input rule")
        else match e with
          | .scalarQuery _ | .arrayQuery _ => throw (invalid "postgresql.0A000" "Subqueries cannot appear in parameter defaults")
          | .column none _ none => throw (invalid "postgresql.42703" "Routine parameter defaults have no column or argument namespace")
          | _ => throw (unsupported "routine.default_operand" "This expression needs another parameter default rule")

private def checkConcrete (profile : Profile) (catalog : Catalog) (r : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (PLift (ConcreteCertificate profile catalog r caller)) := do
  if fuel = 0 then throw exhausted
  let access ← checkProperties r
  unless defaultOrder r do throw (invalid "postgresql.42P13" "Only trailing input parameters can have defaults")
  let ds ← checkDefaults fuel profile catalog r r.defaults
  if (triggerKind? r).isSome && !r.arguments.isEmpty then
    throw (invalid "postgresql.42P13" "A trigger function has no declared arguments")
  if !(r.body matches .plpgsql _) && (outputArgs r).isEmpty && r.arguments.all (fun a => signatureType a.type) then
    unless signatureNamesValid r do
      throw (invalid "postgresql.42P13" "SQL input parameter names must be unique")
    if (triggerKind? r).isSome then
      throw (invalid "postgresql.42P13" "SQL routines cannot return a trigger pseudotype")
  unless (outputArgs r).isEmpty || signatureNamesValid r do throw (invalid "routine_parameter_name" "Duplicate names in the routine argument namespace")
  unless agreesWithOutputs r do throw (invalid "routine_output_signature" "The RETURN declaration conflicts with the output parameters or lacks a result type")
  if supported : headerSupportedAt catalog caller r then
    let ⟨env⟩ ← checkEnvironment profile catalog (scalarParameters r)
    let body ← match checkBody fuel profile catalog r caller with
      | .ok valid => pure valid
      | .error f => do
        if caller.routineInvocationTypes.isSome && caller.registry.isNone then
          if let some witness := FirstFailure.diagnose fuel profile catalog r then
            throw witness.issue.failure
        throw f
    return ⟨⟨env.wellFormed, env.collations, env.supported, supported, access.down, ds.down, body.down⟩⟩
  else throw (unsupported "routine_signature" "Routine argument names or declared types exceed the supported signature profile")

def check (profile : Profile) (catalog : Catalog) (r : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (PLift (Certificate profile catalog r caller)) := do
  if fuel = 0 then throw exhausted
  match h : invocationRoutine r caller.routineInvocationTypes (arrayPolymorphic r) caller.enumInvocation with
  | .ok concrete => return ⟨.atInvocation h (← checkConcrete profile catalog concrete fuel caller).down⟩
  | .error .variadicType => throw (invalid "postgresql.42P13" "A polymorphic VARIADIC parameter must have an array type")
  | .error .undeducibleResult => throw (invalid "postgresql.42P13" "The polymorphic result requires a determining input of the same family")
  | .error .outputConflict => throw (invalid "postgresql.42P13" "The declared return type must agree with the OUT parameter")
  | .error .sqlStandard => throw (invalid "postgresql.42P13" "Unquoted SQL function bodies cannot have polymorphic inputs")
  | .error .invocation => throw (unsupported "routine_polymorphic_invocation" "Supply the invocation's positional input types")
  | .error .argument =>
    if bindingConflict r caller.routineInvocationTypes then
      throw (invalid "postgresql.42883" "The selected declaration cannot bind the supplied polymorphic argument types")
    throw (unsupported "routine_polymorphic_binding" "These inputs do not establish a common polymorphic binding for the selected declaration")
  | .error .unsupportedType =>
    if bindingConflict r caller.routineInvocationTypes then
      throw (invalid "postgresql.42883" "The selected declaration cannot bind the supplied polymorphic argument types")
    throw (unsupported "routine_polymorphic_types" "This invocation requires further polymorphic type or call rules")

def checkDeclared (p : Profile) (catalog : Catalog) (source : Routine) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (DeclaredCertificate p catalog source caller) := do
  match binding : resolveSignature catalog source with
  | .error e => throw (signatureFailure e)
  | .ok effective => return ⟨effective,binding,(← check p catalog effective fuel caller).down⟩

def checkTrigger (profile : Profile) (catalog : Catalog) (r : Routine) (site : TriggerSite) (fuel : Nat := 1024) (caller : PLpgSQL.Caller := {}) :
    Except Failure (TriggerCertificate profile catalog r site caller) := do
  if fuel = 0 then throw exhausted
  let access ← checkProperties r
  if !r.arguments.isEmpty then throw (invalid "postgresql.42P13" "A trigger function has no declared arguments")
  if head : headerSupported r then
    match lang : r.body with
    | .plpgsql block =>
      match h : triggerContext? r catalog site caller with
      | none => throw (unsupported "trigger_invocation_context" "Supply one represented ordinary table, valid firing metadata and disjoint transition table names")
      | some ctx =>
        let ⟨env⟩ ← checkEnvironment profile catalog (parameters r)
        let typed ← PLpgSQL.checkCompiled profile ctx fuel ctx.entryLocals block
        if complete : PLpgSQL.alwaysReturns block then
          have closed : ¬ PLpgSQL.FallsThrough block := fun path => by simp_all [path.noReturn]
          return ⟨block,ctx,lang,head,access.down,h,env.wellFormed,env.collations,env.supported,typed.down,closed⟩
        else throw (unsupported "routine_plpgsql_fallthrough" "The data trigger can reach its end without RETURN")
    | _ => throw (unsupported "trigger_language" "Trigger body analysis requires PL/pgSQL")
  else throw (unsupported "routine_signature" "Unsupported trigger signature")

end SQLean.RoutineContract
