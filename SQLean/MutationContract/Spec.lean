import SQLean.SetReturningContract.Spec
import SQLean.AssignmentContract

/-! Static row, binding and output rules for single-target PostgreSQL data
modification. All relations in the supplied catalog denote writable base
tables. Constraints on stored values and permissions are runtime obligations. -/
namespace SQLean.MutationContract
open Advanced SelectContract

/-- Resolve an explicit list of target column names in written order. -/
def namedTargets (columns : List OutputColumn) (names : List Name) : Option (List OutputColumn) := do
  guard names.Nodup
  names.mapM fun name => match columns.filter (fun column => column.name == name) with
    | [column] => some column
    | _ => none

/-- Disjoint subscript assignments may name the same array more than once.
A whole-column assignment conflicts with any other assignment to that column. -/
def arrayTargets (columns : List OutputColumn) (targets : List ArrayWriteTarget) : Option (List OutputColumn) := do
  guard (targets.all fun t => !t.indices.isEmpty || (targets.filter (fun u => u.column == t.column)).length == 1)
  targets.mapM fun t => match columns.filter (fun col => col.name == t.column) with
    | [col] => some col
    | _ => none

/-- PostgreSQL uses the first n table columns for n inputs when the statement
omits the target column list. Remaining columns receive their defaults. -/
def insertTargets (columns : List OutputColumn) (names : List Name) (n : Nat) : Option (List OutputColumn) := do
  if names.isEmpty then
    guard (n ≤ columns.length)
    return columns.take n
  guard (n = names.length)
  namedTargets columns names

abbrev assignable := AssignmentContract.assignable

/-- A PostgreSQL assignment accepts both widening and narrowing casts
between built-in numeric types. Overflow of a *typed* number is a runtime
obligation, unlike reading the text of an unknown literal. -/
def convertedValue (source target : ScalarType) : LiteralInput.Outcome :=
  if implicitCast source target || (source.numericRank.isSome && target.numericRank.isSome) then .accepted
  else if source.isString && target.numericRank.isSome then .refused "42804"
  else .outside

/-- A direct assignment can coerce through a COLLATE wrapper. An
explicit cast, including a cast to text, removes this privilege. -/
def directConstant : Advanced.Expr → Option (Option String)
  | .null => some none
  | .literal (.text raw) => some (some raw)
  | .collate arg _ => directConstant arg
  | _ => none

def writeConversion (expr : Advanced.Expr) (type : SelectContract.ExprType) (target : ScalarType) :
    LiteralInput.Outcome :=
  if assignable expr type target then .accepted else
    match directConstant expr,type with
    | some none,_ => .accepted
    | some (some raw),_ => LiteralInput.classify target.unmodified raw
    | _,some ty => convertedValue ty.base target
    | _,none => .outside

/-- SELECT assignment consumes the same pending columns that support set
type resolution, including their raw constant keys. A sort key, DISTINCT,
or a set operation can already have resolved an input to text. Expansion
of stars happens before assignment and preserves the projected column order.
In 16.15 an unresolved COLLATE wrapper in a SELECT can raise XX000 for
numeric targets. Keep that case outside the model. The native regression
distinguishes it from a direct VALUES assignment and a sorted SELECT. -/
def projectedInput (input : PendingColumn) (target : ScalarType) : LiteralInput.Outcome :=
  match input.input,input.origin,input.sortKey with
  | .known ty,_,_ => convertedValue ty.base target
  | .unknown true,.unknownConstant,some (none,[]) => .accepted
  | .unknown false,.unknownConstant,some (some raw,[]) => LiteralInput.classify target.unmodified raw
  | _,_,_ => .outside

def projectedInputs : List PendingColumn → List OutputColumn → LiteralInput.Outcome
  | [],[] => .accepted
  | input :: rest,target :: targets =>
    match projectedInput input target.type.base with
    | .accepted => projectedInputs rest targets
    | failure => failure
  | _,_ => .outside

/-- The first failed conversion is independent of the remaining columns.
The query itself, including all explicit casts, was checked first. -/
theorem projectedInputs.firstFailure {input code} {target : OutputColumn}
    (h : projectedInput input target.type.base = .refused code)
    (inputs : List PendingColumn) (targets : List OutputColumn) :
    projectedInputs (input :: inputs) (target :: targets) = .refused code := by
  simp [projectedInputs,h]

theorem projectedInputs.width {inputs targets}
    (h : projectedInputs inputs targets = .accepted) : inputs.length = targets.length := by
  induction inputs generalizing targets with
  | nil => cases targets <;> simp_all [projectedInputs]
  | cons input more ih =>
    cases targets with
    | nil => simp [projectedInputs] at h
    | cons target tail =>
      cases result : projectedInput input target.type.base <;>
        simp [projectedInputs,result] at h
      simpa using ih h

inductive WriteInputs (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) : List (Option Advanced.Expr) → List OutputColumn → List Parameter → Prop where
  | nil : WriteInputs profile catalog params env scope [] [] []
  | defaultValue (tail : WriteInputs profile catalog params env scope exprs columns uses) :
      WriteInputs profile catalog params env scope (none :: exprs) (column :: columns) uses
  | defaultExpr (tail : WriteInputs profile catalog params env scope exprs columns uses) :
      WriteInputs profile catalog params env scope (some .setToDefault :: exprs) (column :: columns) uses
  | cons (typed : ExprValidCore (QueryValid profile catalog params) params env scope expr type uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params env scope expr type derivation)
      (cast : writeConversion expr type column.type.base = .accepted)
      (tail : WriteInputs profile catalog params env scope exprs columns remaining) :
      WriteInputs profile catalog params env scope (some expr :: exprs) (column :: columns) (uses ++ remaining)

theorem WriteInputs.width (h : WriteInputs profile catalog params env scope exprs columns uses) :
    exprs.length = columns.length := by
  induction h <;> simp_all

abbrev WriteRow (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (scope : SelectContract.Scope) (exprs : List Advanced.Expr) :=
  WriteInputs profile catalog params env scope (exprs.map some)

inductive InsertRows (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (valueScope : SelectContract.Scope) (columns : List OutputColumn) : List (List (Option Advanced.Expr)) → List Parameter → Prop where
  | nil : InsertRows profile catalog params env valueScope columns [] []
  | cons (row : WriteInputs profile catalog params env valueScope exprs columns uses)
      (tail : InsertRows profile catalog params env valueScope columns rows remaining) :
      InsertRows profile catalog params env valueScope columns (exprs :: rows) (uses ++ remaining)

def assignableOutputs : List OutputColumn → List OutputColumn → Bool
  | [], [] => true
  | source :: sources, target :: targets =>
      convertedValue source.type.base target.type.base == .accepted && assignableOutputs sources targets
  | _, _ => false

inductive InsertInput (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (valueScope : SelectContract.Scope) (columns : List OutputColumn) : List Name → InsertSource → List Parameter → Prop where
  | defaults : InsertInput profile catalog params env valueScope columns [] .defaultValues []
  | values (nonempty : first ≠ []) (targets : insertTargets columns names first.length = some written)
      (rows : InsertRows profile catalog params env valueScope written ((first :: rest).map (List.map some)) uses) :
      InsertInput profile catalog params env valueScope columns names (.values (first :: rest)) uses
  | defaultsInRows (nonempty : first ≠ []) (targets : insertTargets columns names first.length = some written)
      (rows : InsertRows profile catalog params env valueScope written (first :: rest) uses) :
      InsertInput profile catalog params env valueScope columns names (.valuesWithDefaults (first :: rest)) uses
  | query (child : QueryValid profile catalog params (CTEEnv.nested env) source output uses)
      (targets : insertTargets columns names output.length = some written)
      (casts : assignableOutputs output written = true) :
      InsertInput profile catalog params env valueScope columns names (.query source) uses
  | contextual (child : QueryValid profile catalog params (CTEEnv.nested env) source output uses)
      (operand : SetOperandValid profile catalog params (CTEEnv.nested env) source inputs uses)
      (targets : insertTargets columns names output.length = some written)
      (casts : projectedInputs inputs written = .accepted) :
      InsertInput profile catalog params env valueScope columns names (.query source) uses
  | projectSet (child : SetReturningContract.Valid profile catalog params env source output uses)
      (targets : insertTargets columns names output.length = some written)
      (casts : assignableOutputs output written = true) :
      InsertInput profile catalog params env valueScope columns names (.query source) uses

/-- A represented immediate, unconditional unique index is a sufficient
arbiter even if the inference specification carries an additional predicate. -/
def matchesArbiter (table : CatalogTable) : ConflictTarget → Bool
  | .columns names =>
    !names.isEmpty && names.all (fun n => table.columns.any (·.name == n)) &&
      table.keys.any (fun key => names.all key.contains && key.all names.contains)
  | .constraint name => table.namedKeys.any fun (n, key) => n == name && !key.isEmpty &&
      key.all (fun k => table.columns.any (·.name == k))

/-- Predicates in this fragment have no subqueries, aggregates, window
functions or user-supplied operators. Names still need the target scope. -/
def indexExpr : Advanced.Expr → Bool
  | .literal _ | .null | .column .. | .parameter _ => true
  | .isNull x _ | .unary _ x => indexExpr x
  | .binary _ x y => indexExpr x && indexExpr y
  | _ => false

def inferenceShape (target : ConflictTarget) (p : Option Advanced.Expr) : Bool :=
  match target with
  | .columns _ => p.all indexExpr
  | .constraint _ => p.isNone

/-- The index-predicate context disallows a sublink at transformation
time, before examining the subquery or checking for index applicability.
Follow only the first operand of operators to preserve error order. -/
def forbiddenSublink : Advanced.Expr → Bool
  | .scalarQuery _ | .arrayQuery _ | .exists _ | .inQuery .. | .quantifiedQuery .. => true
  | .isNull e _ | .unary _ e | .binary _ e _ => forbiddenSublink e
  | _ => false

theorem forbiddenSublink.excludesIndexExpr {e : Advanced.Expr}
    (h : forbiddenSublink e = true) : indexExpr e = false := by
  induction e using forbiddenSublink.induct <;>
    simp_all [forbiddenSublink,indexExpr]

def forbiddenInference (table : CatalogTable) (target : ConflictTarget) (p : Option Advanced.Expr) : Bool :=
  match target with
  | .columns names =>
    !names.isEmpty && names.all (fun n => table.columns.any (·.name == n)) && p.any forbiddenSublink
  | _ => false

theorem forbiddenInference.excludesShape {table target cond}
    (h : forbiddenInference table target cond = true) : inferenceShape target cond = false := by
  cases target <;> cases cond <;> simp [forbiddenInference,inferenceShape] at *
  exact forbiddenSublink.excludesIndexExpr h.2

/-- An ordinary binary operator transforms its left subtree before
the forbidden sublink on the right. AND and OR additionally coerce their
left arguments before transforming the right. -/
def precedingInference? (table : CatalogTable) (target : ConflictTarget) (p : Option Advanced.Expr) :
    Option (Bool × Advanced.Expr) := do
  let some (.binary op lhs rhs) := p | none
  guard (forbiddenInference table target (some rhs))
  let admitted : Bool := match lhs with
    | .cast arg _ | .pgScalar (.booleanTest ..) [arg] => indexExpr arg
    | .call _ args => args.all indexExpr
    | _ => indexExpr lhs
  guard admitted
  return (op == .and || op == .or, lhs)

def upsertScope (target : SelectContract.Scope) : SelectContract.Scope :=
  target ++ SelectContract.Scope.ofOutput "excluded" target.output

inductive ConflictActionValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (target : SelectContract.Scope) : ConflictAction → List Parameter → Prop where
  | nothing : ConflictActionValid profile catalog params env target .nothing []
  | update (nonempty : assignments ≠ [])
      (targets : namedTargets target.output (assignments.map Advanced.Assignment.column) = some written)
      (writes : WriteRow profile catalog params env (upsertScope target)
        (assignments.map Advanced.Assignment.value) written writeUses)
      (condition : PredicateValidCore (QueryValid profile catalog params) profile params env
        (upsertScope target) predicate whereUses) :
      ConflictActionValid profile catalog params env target (.update assignments predicate) (writeUses ++ whereUses)

/-- PostgreSQL 16 transforms an inference WHERE expression in index
predicate context. With an unconditional matching index it does not coerce the
expression to Boolean, unlike the WHERE clause on the DO UPDATE action. -/
inductive InferenceValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) : Option Advanced.Expr → List Parameter → Prop where
  | absent : InferenceValid profile catalog params env scope none []
  | present (typed : ExprValidCore (QueryValid profile catalog params) params env scope e t uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params env scope e t d) :
      InferenceValid profile catalog params env scope (some e) uses

inductive ConflictValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (name : Name) (schema : Option Name) (scope : SelectContract.Scope) :
    Option OnConflict → List Parameter → Prop where
  | absent : ConflictValid profile catalog params env name schema scope none []
  | untargeted : ConflictValid profile catalog params env name schema scope (some ⟨none, .nothing, none⟩) []
  | targeted (resolved : catalog.filter (fun t => t.matchesReference name schema) = [table])
      (index : matchesArbiter table target = true) (shape : inferenceShape target predicate = true)
      (inference : InferenceValid profile catalog params env scope predicate arbiterUses)
      (action : ConflictActionValid profile catalog params env scope command actionUses) :
      ConflictValid profile catalog params env name schema scope (some ⟨some target, command, predicate⟩)
        (arbiterUses ++ actionUses)

theorem noUntargetedUpdate : ¬ ConflictValid p c ps env n ns scope
    (some ⟨none,.update xs pred,none⟩) uses := by
  intro h
  cases h

/-- A single MERGE source has one visible relation name. PostgreSQL checks
this name against the target even for different schema-qualified identities. -/
def mergeSourceName : From → Option Name
  | .table name alias .. => some (alias.getD name)
  | .derived _ alias _ false => some alias
  | _ => none

/-- The top-level namespace of an unaliased JOIN does not have a relation
name. Its component names are resolved in ON and WHEN as usual, so a
duplicate with the target matters only at the point of lookup. -/
def namedMergeTree : Advanced.From → Bool
  | .join _ left right _ => namedMergeTree left && namedMergeTree right
  | source => (mergeSourceName source).isSome

def mergeNamespace (source : Advanced.From) : Option (Option Name) := do
  guard (namedMergeTree source)
  return mergeSourceName source

/-- System attributes are visible only on base relations, independently
of the user column label space. Check the relation qualifier first. Keep
these attributes out of both unqualified and qualified star expansion. -/
def physicalResult (scope : SelectContract.Scope) (item : Advanced.SelectItem) :
    Option (Except String OutputColumn) := do
  let .expression (.column qualifier attr schema) label := item | none
  guard (label.all (fun n => !n.isEmpty && n.utf8ByteSize ≤ 63) && schema != some "pg_temp")
  let ty ← match attr with
    | "ctid" => some CatalogAtom.tid
    | "tableoid" => some CatalogAtom.oid
    | "xmin" | "xmax" => some CatalogAtom.xid
    | _ => none
  let candidates ← match qualifier, schema with
    | none,none => pure scope.relations
    | some alias,ns => pure (scope.matchingRelations alias ns)
    | _,_ => none
  guard (candidates.all (fun r => r.origin.isBase && r.visible && !r.columns.any (·.name == attr)))
  match candidates with
  | [r] => return .ok ⟨label.getD attr,⟨.catalogAtom ty,r.nullable⟩,none⟩
  | _ :: _ :: _ => return .error (if qualifier.isSome then "42P09" else "42702")
  | _ => none

inductive DeleteColumns (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) :
    List Advanced.SelectItem → List OutputColumn → List Parameter → Prop where
  | nil : DeleteColumns profile catalog params env scope [] [] []
  | physical (field : physicalResult scope item = some (.ok col))
      (tail : DeleteColumns profile catalog params env scope rest cols uses) :
      DeleteColumns profile catalog params env scope (item :: rest) (col :: cols) uses
  | ordinary (head : ItemsValidCore (QueryValid profile catalog params) profile params env scope [item] out uses)
      (tail : DeleteColumns profile catalog params env scope rest cols remaining) :
      DeleteColumns profile catalog params env scope (item :: rest) (out ++ cols) (uses ++ remaining)

/-- Resolve the base column only in the target. Subscript expressions use
the action namespace, which differs for MATCHED and NOT MATCHED. -/
inductive ArrayWriteType (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) (column : OutputColumn) :
    List Subscript → ScalarType → List Parameter → Prop where
  | whole : ArrayWriteType p catalog params env scope column [] column.type.base []
  | array (base : column.type.base = .array elem) (present : indices ≠ []) (limit : indices.length ≤ 6)
      (bounds : SubscriptsValidCore (QueryValid p catalog params) params env scope indices uses)
      (collations : ExprCollationListValidCore (QueryValid p catalog params) p params env scope
        (indices.flatMap Subscript.expressions) types derivations) :
      ArrayWriteType p catalog params env scope column indices
        (if indices.any Subscript.isSlice then .array elem else elem) uses

structure WriteParameters where
  bounds : List Parameter
  values : List Parameter
  interleaved : List Parameter

inductive ArrayWrites (p : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) : List ArrayWriteTarget → List Advanced.Expr →
    List OutputColumn → WriteParameters → Prop where
  | nil : ArrayWrites p catalog params env scope [] [] [] ⟨[],[],[]⟩
  | cons {t : ArrayWriteTarget} {more : WriteParameters} (ty : ArrayWriteType p catalog params env scope c t.indices effective bounds)
      (allowed : t.indices.isEmpty || !(value matches .setToDefault))
      (write : WriteRow p catalog params env scope [value] [{c with type := ⟨effective,true⟩}] uses)
      (tail : ArrayWrites p catalog params env scope ts vs cs more) :
      ArrayWrites p catalog params env scope (t :: ts) (value :: vs) (c :: cs)
        ⟨bounds ++ more.bounds,uses ++ more.values,bounds ++ uses ++ more.interleaved⟩

/-- A row constructor distributes its expressions over the target columns.
A SELECT without FROM, predicates or modifiers returns one projected row in
the enclosing MERGE scope. Keep the grouped spelling in the statement AST. -/
def mergeAssignedValues (sets : List MutationSet) : Option (List (Name × Advanced.Expr)) := do
  let groups ← sets.mapM fun set => do
    match set with
    | .single t value => do
      guard t.steps.isEmpty
      return [(t.name,value)]
    | .multiple ts source => do
      guard (!ts.isEmpty && ts.all (·.steps.isEmpty))
      let values ← match source with
        | .row values => pure values
        | .scalarQuery q => do
          let .select s := q.body | none
          guard (q == {body := .select {items := s.items}})
          s.items.mapM fun i => do
            let .expression v _ := i | none
            guard (!(v matches .setToDefault))
            return v
        | _ => none
      guard (ts.length == values.length && !values.any (fun e => e matches .pgScalar (.recordStar _) _))
      return (ts.map (·.name)).zip values
  return groups.flatten

inductive MergeActionValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (target source : SelectContract.Scope) : MergeAction → List Parameter → Prop where
  | insertArray {ts : List ArrayWriteTarget} {order : WriteParameters} (targets : arrayTargets target.output ts = some cols) (present : ts ≠ [])
      (writes : ArrayWrites profile catalog params env source ts values cols order) :
      MergeActionValid profile catalog params env target source (.insertTargets ts values overriding) (order.bounds ++ order.values)
  | groups (projected : mergeAssignedValues xs = some pairs) (present : pairs ≠ [])
      (targets : namedTargets target.output (pairs.map Prod.fst) = some columns)
      (writes : WriteRow profile catalog params env (target ++ source) (pairs.map Prod.snd) columns uses) :
      MergeActionValid profile catalog params env target source (.updateSets xs) uses
  | updateArray {xs : List (ArrayWriteTarget × Advanced.Expr)} {order : WriteParameters} (targets : arrayTargets target.output (xs.map Prod.fst) = some cols) (present : xs ≠ [])
      (writes : ArrayWrites profile catalog params env (target ++ source) (xs.map Prod.fst) (xs.map Prod.snd) cols order) :
      MergeActionValid profile catalog params env target source (.updateTargets xs) order.interleaved
  | nothing : MergeActionValid profile catalog params env target source (.nothing matched) []
  | delete : MergeActionValid profile catalog params env target source .delete []
  | defaults : MergeActionValid profile catalog params env target source .insertDefaults []
  | insert (nonempty : values ≠ [])
      (targets : insertTargets target.output names values.length = some written)
      (writes : WriteRow profile catalog params env source values written uses) :
      MergeActionValid profile catalog params env target source (.insert names values overriding) uses
  | update (nonempty : assignments ≠ [])
      (targets : namedTargets target.output (assignments.map Advanced.Assignment.column) = some written)
      (writes : WriteRow profile catalog params env (target ++ source)
        (assignments.map Advanced.Assignment.value) written uses) :
      MergeActionValid profile catalog params env target source (.update assignments) uses

/-- An unconditional branch closes its own match category. Conditions and
assignments contribute parameter occurrences in their original lexical order. -/
inductive MergeWhenValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv)
    (target source : SelectContract.Scope) : List MergeWhen → List Parameter → Prop where
  | nil : MergeWhenValid profile catalog params env target source [] []
  | cons (reachable : clause.condition.isSome ||
        rest.all (fun later => later.action.matched != clause.action.matched))
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params env
        (if clause.action.matched then target ++ source else source) clause.condition conditionUses)
      (action : MergeActionValid profile catalog params env target source clause.action actionUses)
      (tail : MergeWhenValid profile catalog params env target source rest tailUses) :
      MergeWhenValid profile catalog params env target source (clause :: rest) (conditionUses ++ actionUses ++ tailUses)

/-- PostgreSQL 16.15 transforms MERGE ON as an expression without the
Boolean coercion used for WHEN, WHERE and ordinary JOIN ON. Preserve the
actual expression type (including unknown) and its collation derivation.
This certifies parse analysis only, with no claim about its truth value
or the success of planning or execution. -/
inductive MergeJoinValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (env : CTEEnv) (scope : SelectContract.Scope) (expr : Advanced.Expr) : List Parameter → Prop where
  | expression (typed : ExprValidCore (QueryValid profile catalog params) params env scope expr type uses)
      (collation : ExprCollationValidCore (QueryValid profile catalog params) profile params env scope expr type derivation) :
      MergeJoinValid profile catalog params env scope expr uses

inductive BodyValidIn (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) (env : CTEEnv) :
    Advanced.Statement → List OutputColumn → List Parameter → Prop where
  | merge (target : SourceValid profile catalog params [] (some (.table m.table m.alias [] m.schema)) targetScope targetUses)
      (sourceName : mergeNamespace m.source = some relation)
      (distinctName : relation ≠ some (m.alias.getD m.table))
      (source : SourceValid profile catalog params env (some m.source) sourceScope sourceUses)
      (join : MergeJoinValid profile catalog params env (targetScope ++ sourceScope) m.on joinUses)
      (nonempty : m.clauses ≠ [])
      (actions : MergeWhenValid profile catalog params env targetScope sourceScope m.clauses actionUses) :
      BodyValidIn profile catalog params env (.merge m) [] (targetUses ++ sourceUses ++ joinUses ++ actionUses)
  | deletePhysical (target : SourceValid profile catalog params [] (some (.table d.table d.alias [] d.schema)) targetScope targetUses)
      (source : SourceValid profile catalog params env d.usingSource sourceScope sourceUses)
      (namespaces : JoinAliasesDistinct targetScope sourceScope)
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params env
        (targetScope ++ sourceScope) d.whereClause whereUses)
      (result : DeleteColumns profile catalog params env (targetScope ++ sourceScope) d.returning output resultUses) :
      BodyValidIn profile catalog params env (.delete d) output (targetUses ++ sourceUses ++ whereUses ++ resultUses)
  | delete (target : SourceValid profile catalog params [] (some (.table d.table d.alias [] d.schema)) targetScope targetUses)
      (source : SourceValid profile catalog params env d.usingSource sourceScope sourceUses)
      (namespaces : JoinAliasesDistinct targetScope sourceScope)
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params env (targetScope ++ sourceScope) d.whereClause whereUses)
      (result : ItemsValidCore (QueryValid profile catalog params) profile params env (targetScope ++ sourceScope) d.returning output resultUses) :
      BodyValidIn profile catalog params env (.delete d) output (targetUses ++ sourceUses ++ whereUses ++ resultUses)
  | update (target : SourceValid profile catalog params [] (some (.table u.table u.alias [] u.schema)) targetScope targetUses)
      (source : SourceValid profile catalog params env u.fromSource sourceScope sourceUses)
      (namespaces : JoinAliasesDistinct targetScope sourceScope)
      (nonempty : u.assignments ≠ [])
      (targets : namedTargets targetScope.output (u.assignments.map Advanced.Assignment.column) = some written)
      (writes : WriteRow profile catalog params env (targetScope ++ sourceScope) (u.assignments.map Advanced.Assignment.value) written writeUses)
      (predicate : PredicateValidCore (QueryValid profile catalog params) profile params env (targetScope ++ sourceScope) u.whereClause whereUses)
      (result : ItemsValidCore (QueryValid profile catalog params) profile params env (targetScope ++ sourceScope) u.returning output resultUses) :
      BodyValidIn profile catalog params env (.update u) output (targetUses ++ writeUses ++ sourceUses ++ whereUses ++ resultUses)
  | insert (header : i.headerAllowed = true) (target : SourceValid profile catalog params [] (some (.table i.table i.alias [] i.schema)) scope targetUses)
      (input : InsertInput profile catalog params env .empty scope.output i.columns i.source writeUses)
      (conflict : ConflictValid profile catalog params env i.table i.schema scope i.onConflict conflictUses)
      (result : ItemsValidCore (QueryValid profile catalog params) profile params env scope i.returning output resultUses) :
      BodyValidIn profile catalog params env (.insert i) output (targetUses ++ writeUses ++ conflictUses ++ resultUses)

/-- A standalone mutation begins without any common table expressions. -/
abbrev BodyValid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :=
  BodyValidIn profile catalog params []

inductive Valid (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv) :
    Advanced.Statement → List OutputColumn → Prop where
  | certified (environment : WellFormedEnvironment catalog params)
      (collations : CollationEnvironment profile catalog) (supported : SupportedEnvironment catalog params)
      (body : BodyValid profile catalog params statement output uses) (order : ParameterOrder uses) :
      Valid profile catalog params statement output

structure Certificate (profile : Profile) (catalog : Catalog) (params : SelectContract.ParameterEnv)
    (statement : Advanced.Statement) where
  output : List OutputColumn
  valid : Valid profile catalog params statement output

end SQLean.MutationContract
