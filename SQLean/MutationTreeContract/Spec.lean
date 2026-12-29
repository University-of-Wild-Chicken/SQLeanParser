import SQLean.WithContract.Spec

/-! PostgreSQL 16.15 write-target analysis. The catalog is a complete inventory of
visible writable base tables. Cursor position, inheritance expansion, permissions
and row effects belong to execution. -/
namespace SQLean.MutationTreeContract
open Advanced SelectContract

def profileName := "sqlean-pg16-mutation-targets-v0.1"

def relationName : List Name → Option (Name × Option Name)
  | [n] => some (n,none)
  | [s,n] => some (n,some s)
  | _ => none

def assignedName (target : MutationColumnTarget) : Option Name := do
  guard target.steps.isEmpty
  return target.name

/-- No inner range table, unknown constants, aggregates or set-returning
calls. These expressions keep their input scope and type in a single
SELECT list. In particular, a string literal or NULL could acquire text
type in a subquery before assignment coercion. -/
private def projectionExpr : Advanced.Expr → Bool
  | .literal (.int _) | .literal (.bool _) | .column .. => true
  | .binary op left right =>
    (op matches .add | .sub | .mul | .div | .mod) && projectionExpr left && projectionExpr right
  | _ => false

/-- A row supplies simultaneous assignment expressions. A SELECT without
range, filters, grouping or pagination supplies one row for this fragment. -/
def assignmentValues : Advanced.Expr → Option (List Advanced.Expr)
  | .row values => do
    guard (!values.any (fun e => e matches .pgScalar (.recordStar _) _))
    return values
  | .scalarQuery q => do
    let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
    items.mapM fun
      | .expression e _ => if projectionExpr e then some e else none
      | _ => none
  | _ => none

def wrongWidth : MutationSet → Bool
  | .multiple targets source => (assignmentValues source).any (fun xs => targets.length != xs.length)
  | _ => false

private def expandSet : MutationSet → Option (List Advanced.Assignment)
  | .single target value => do return [⟨← assignedName target,value⟩]
  | .multiple targets rhs => do
    let values ← assignmentValues rhs
    guard (targets.length == values.length)
    (targets.zip values).mapM fun (t,v) => do return ⟨← assignedName t,v⟩

def assignments (xs : List MutationSet) : Option (List Advanced.Assignment) := do
  return (← xs.mapM expandSet).flatten

private theorem wrongWidth_none {x : MutationSet} (h : wrongWidth x = true) : expandSet x = none := by
  cases x with
  | single => contradiction
  | multiple targets source =>
    cases w : assignmentValues source with
    | none => simp [wrongWidth, w] at h
    | some values =>
      simp [wrongWidth, w] at h
      simp [expandSet, w, h, guard]

theorem assignments_wrongWidth {xs : List MutationSet} (h : xs.any wrongWidth = true) :
    assignments xs = none := by
  have missing : xs.mapM expandSet = none := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      cases h with
      | inl first => simp [List.mapM_cons, wrongWidth_none first]
      | inr later =>
        rw [List.mapM_cons, ih later]
        cases expandSet x <;> rfl
  simp [assignments, missing]

def filterExpr (source : Option From) : Option MutationFilter → Option (Option Advanced.Expr)
  | none => some none
  | some (.predicate e) => some (some e)
  | some (.currentOf cursor) => do guard (source.isNone && !cursor.isEmpty); return none

/-- PostgreSQL combines consecutive brackets into one subscripting assignment.
A field access requires its composite descriptor. -/
def arrayTarget (t : MutationColumnTarget) : Option ArrayWriteTarget := do
  let groups ← t.steps.mapM fun step => match step with
    | .subscripts values => some values
    | _ => none
  return ⟨t.name,groups.flatten⟩

def arraySets (sets : List MutationSet) : Option (List (ArrayWriteTarget × Advanced.Expr)) :=
  sets.mapM fun x => match x with
    | .single t e => do return (← arrayTarget t,e)
    | .multiple .. => none

def oneInput : InsertSource → Option (List Advanced.Expr)
  | .values [vs] => some vs
  | .valuesWithDefaults [vs] => some (vs.map (·.getD .setToDefault))
  | _ => none

private def conflictKey (e : ConflictElement) : Option Name := do
  guard (e.collation.isNone && e.opclass.isNone && e.parameters.isEmpty && e.descending.isNone && e.nullsFirst.isNone)
  let .column none n none := e.expression | none
  return n

private def conflictDef (pair : Option WrittenConflictTarget × WrittenConflictAction) : Option OnConflict := do
  let (target, predicate) ← match pair.1 with
    | none => pure (none,none)
    | some (.constraint n) => pure (some (.constraint n),none)
    | some (.index keys cond) => do pure (some (.columns (← keys.mapM conflictKey)),cond)
  let action ← match pair.2 with
    | .nothing => pure ConflictAction.nothing
    | .update xs pred => do pure (.update (← assignments xs) pred)
  return ⟨target,action,predicate⟩

def ordinary : MutationTree → Option Advanced.Statement
  | .insert cmd => do
    guard cmd.intoTarget.isNone
    let (name,schema) ← relationName cmd.target.path
    let conflict ← cmd.conflict.mapM conflictDef
    let columns ← cmd.columns.mapM assignedName
    return .insert {
      table := name, schema, alias := cmd.target.alias, columns,
      source := cmd.source, overriding := cmd.overriding, onConflict := conflict, returning := cmd.returning}
  | .update t xs src pred ret => do
    let (name,schema) ← relationName t.path
    let written ← assignments xs
    let condition ← filterExpr src pred
    return .update {
      table := name, schema, alias := t.alias, assignments := written,
      whereClause := condition, returning := ret, fromSource := src}
  | .delete t src pred ret => do
    let (name,schema) ← relationName t.path
    let condition ← filterExpr src pred
    return .delete {
      table := name, schema, alias := t.alias, whereClause := condition,
      returning := ret, usingSource := src}
  | .merge t src cond cs => do
    let (name,schema) ← relationName t.path
    return .merge ⟨name,schema,t.alias,src,cond,cs⟩
  | _ => none

def bindingBody (t : MutationTree) : Option WithBody :=
  match t,ordinary t with
  | .selectQuery q none,_ => some (.query q)
  | _,some (.insert cmd) => some (.insert cmd)
  | _,some (.update cmd) => some (.update cmd)
  | _,some (.delete cmd) => some (.delete cmd)
  | _,_ => none

def binding (p : MutationCTE × MutationTree) : Option WithBinding := do
  guard (p.1.search.isNone && p.1.cycle.isNone)
  return ⟨p.1.name,p.1.columns,p.1.materialized,← bindingBody p.2⟩

def targetIssue (catalog : Catalog) (target : MutationRelation) : Option String := do
  let (n,s) ← relationName target.path
  guard (!(catalog.any (fun t => t.matchesReference n s)))
  return "42P01"

/-- Walk the first input PostgreSQL opens while transforming a FROM item.
Function and lateral expression analysis can require a separate resolver. -/
private def firstRange : From → Option (Name × Option Name)
  | .table n _ _ ns => some (n,ns)
  | .decorated _ (.database _) _ => none
  | .decorated base _ _ => firstRange base
  | .join _ left _ _ => firstRange left
  | _ => none

private def literalItem : Advanced.SelectItem → Bool
  | .expression (.literal _) _ | .expression .null _ => true
  | _ => false

private def inertWindow (q : Advanced.Query) : Bool :=
  q.orderBy.isEmpty && q.offset.isNone && (q.limit.isNone || q.limit == some .null) &&
    q.locking.all (fun lock => lock.targets.isEmpty)

private def selectStart (catalog : Catalog) (visible : List Name) (q : Advanced.Query) (s : Advanced.Select) :
    Option (Except String Nat) := do
  if let some source := s.source then
    let (n,ns) ← firstRange source
    guard (ns.isSome || !visible.contains n)
    guard (!catalog.any (fun t => t.matchesReference n ns))
    return .error "42P01"
  if s.items == [.all none none] then return .error "42601"
  guard (s.items.all literalItem)
  if s.items.isEmpty && s.groupBy.all (· == .setToDefault) && s.whereClause.all (· == .setToDefault) &&
    s.having.all (· == .setToDefault) && q.orderBy.all (fun o => o.expr == .setToDefault) &&
    (!s.groupBy.isEmpty || s.whereClause.isSome || s.having.isSome || !q.orderBy.isEmpty) then return .error "42601"
  guard (s == {items := s.items, distinct := s.distinct})
  guard (inertWindow q && (!s.distinct || q.locking.isEmpty))
  return .ok s.items.length

private def queryStart (catalog : Catalog) : Nat → List Name → Advanced.Query → Option (Except String Nat)
  | 0,_,_ => none
  | fuel+1,visible,q => do
    let mut names := visible
    guard (!q.recursive || q.ctes.isEmpty)
    guard ((q.ctes.map (·.name)).Nodup)
    for item in q.ctes do
      match ← queryStart catalog fuel names item.query with
      | .error code => return .error code
      | .ok width =>
        if item.columns.length > width then return .error "42P10"
        names := item.name :: names
    match q.body with
    | .select s => selectStart catalog names q s
    | .namedWindows s defs [] =>
      guard ((defs.map (·.name)).Nodup && defs.all fun d => d.specification == {})
      selectStart catalog names q s
    | .values [row] =>
      guard (inertWindow q)
      if row == [.setToDefault] then return .error "42601"
      guard (row.all (fun v => v matches .literal _ | .null))
      return .ok row.length
    | .set _ _ l r =>
      guard (inertWindow q)
      match ← queryStart catalog fuel names l with
      | .error code => return .error code
      | .ok 0 => guard ((← queryStart catalog fuel names r) matches .ok 0); return .ok 0
      | .ok _ => none
    | _ => none

private def afterTarget (catalog : Catalog) (t : MutationRelation) (rest : Option String) :=
  (targetIssue catalog t).orElse (fun _ => if (relationName t.path).isSome then rest else none)

private def bareSetIssue (src : Option From) (filter : Option MutationFilter)
    (xs : List MutationSet) : Option String := do
  guard (src.isNone && filter.isNone)
  let [.multiple targets rhs] := xs | none
  match rhs with
  | .row values =>
    guard (values.all (fun v => v matches .literal _ | .null | .setToDefault))
    guard (targets.length != values.length)
    return "42601"
  | .literal _ | .setToDefault | .null => return "0A000"
  | _ => none

/-- PostgreSQL resolves the destination before validating subscripting. Limit
the fast rejection to a single assignment with a statically inert RHS. -/
private def targetWriteIssue (catalog : Catalog) (t : MutationRelation)
    (target : MutationColumnTarget) (rhs : Advanced.Expr) : Option String := do
  guard (rhs matches .literal _ | .null | .setToDefault)
  let (name,schema) ← relationName t.path
  let [rel] := catalog.filter (fun r => r.matchesReference name schema) | none
  let cols := rel.columns.filter (fun col => col.name == target.name)
  if cols.isEmpty then return "42703"
  let [col] := cols | none
  match target.steps with
  | [.star] => return "0A000"
  | [.subscripts (_ :: _)] =>
    if rhs matches .setToDefault then return "0A000"
    if col.type.name matches .int | .smallInt | .bigInt | .bool | .text | .numeric then return "42804"
    none
  | _ => none

private def directIssue (catalog : Catalog) : MutationTree → Option String
  | .selectQuery _ (some _) => some "42601"
  | .merge target .. | .delete target .. => targetIssue catalog target
  | .update t xs src filter _ => afterTarget catalog t ((bareSetIssue src filter xs).orElse fun _ => do
    guard (src.isNone && filter.isNone)
    let [.single target rhs] := xs | none
    targetWriteIssue catalog t target rhs)
  | .insert cmd => afterTarget catalog cmd.target
      (if cmd.columns.isEmpty && cmd.intoTarget.isSome then some "42601" else do
        let [target] := cmd.columns | none
        let [value] ← oneInput cmd.source | none
        targetWriteIssue catalog cmd.target target value)
  | _ => none

/-- A WITH clause inside a CTE can shadow an outer definition. Analyze its
children in order before the outer mutation opens its destination relation. -/
private def declarationStart (catalog : Catalog) : Nat → List Name → MutationTree → Option (Except String Nat)
  | 0,_,_ => none
  | fuel+1,visible,tree => do
    match tree with
    | .selectQuery q none => queryStart catalog fuel visible q
    | .selectQuery _ (some _) => return .error "42601"
    | .common false bs body =>
      guard (!(bs.isEmpty) && (bs.map (·.1.name)).Nodup)
      let mut seen := visible
      for (header,child) in bs do
        guard (header.search.isNone && header.cycle.isNone)
        match ← declarationStart catalog fuel seen child with
        | .error code => return .error code
        | .ok width =>
          if header.columns.length > width then return .error "42P10"
          seen := header.name :: seen
      declarationStart catalog fuel seen body
    | _ => do return .error (← directIssue catalog tree)

private def bindingIssues (catalog : Catalog) (recursive : Bool) (body : MutationTree) :
    List Name → List (MutationCTE × MutationTree) → Option String
  | _,[] => directIssue catalog body
  | visible,(header, child) :: tail => do
    let allowedNames := if recursive then header.name :: visible else visible
    match ← declarationStart catalog 64 allowedNames child with
    | .error code => return code
    | .ok width =>
      if header.columns.length > width then return "42P10"
      if header.search.isSome || header.cycle.isSome then return "42601"
      bindingIssues catalog recursive body (header.name :: visible) tail

/-- First proven native analysis failure. A dependent prefix leaves the query
to the typed judgments below. -/
def issue (catalog : Catalog) (tree : MutationTree) : Option String :=
  match tree with
  | .derivedRange outer child .. =>
    if !outer.ctes.isEmpty then none else match child with
    | .selectQuery q (some _) => if q.ctes.isEmpty then some "42601" else none
    | .common false [(header,body)] _ =>
      if header.search.isNone && header.cycle.isNone then directIssue catalog body else none
    | _ => none
  | .common recursive binds body =>
    if recursive && (body matches .merge ..) then some "42601"
    else if !(binds.map (fun p => p.1.name)).Nodup then
      if binds.any (fun entry => entry.2 matches .merge ..) then none else some "42712"
    else if binds.any (fun entry => entry.2 matches .merge ..) then some "0A000"
    else if recursive && binds.length != 1 then none else bindingIssues catalog recursive body [] binds
  | _ => directIssue catalog tree

inductive Body (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) : MutationTree → List OutputColumn → Prop where
  | mutation (lowered : ordinary t = some stmt) (valid : MutationContract.Valid p c ps stmt out) : Body p c ps t out
  | updateSubscripts (identity : relationName target.path = some (name,schema))
      (environment : WellFormedEnvironment c ps) (collations : CollationEnvironment p c) (types : SupportedEnvironment c ps)
      (targetScope : SourceValid p c ps [] (some (.table name target.alias [] schema)) scope tq)
      (source : SourceValid p c ps [] src extra sq) (names : JoinAliasesDistinct scope extra)
      (items : arraySets sets = some pairs) (nonempty : pairs ≠ [])
      (columns : MutationContract.arrayTargets scope.output (pairs.map Prod.fst) = some cols)
      (writes : MutationContract.ArrayWrites p c ps [] (scope ++ extra) (pairs.map Prod.fst) (pairs.map Prod.snd) cols w)
      (filter : filterExpr src pred = some condition)
      (whereClause : PredicateValidCore (QueryValid p c ps) p ps [] (scope ++ extra) condition pq)
      (returning : ItemsValidCore (QueryValid p c ps) p ps [] (scope ++ extra) ret out rq)
      (order : ParameterOrder (tq ++ w.interleaved ++ sq ++ pq ++ rq)) :
      Body p c ps (.update target sets src pred ret) out
  | insertSubscripts (identity : relationName i.target.path = some (name,schema))
      (environment : WellFormedEnvironment c ps) (collations : CollationEnvironment p c) (types : SupportedEnvironment c ps)
      (targetScope : SourceValid p c ps [] (some (.table name i.target.alias [] schema)) scope tq)
      (args : i.columns.mapM arrayTarget = some ts) (present : ts ≠ [])
      (source : oneInput i.source = some vs) (simple : i.intoTarget.isNone && i.conflict.isNone)
      (columns : MutationContract.arrayTargets scope.output ts = some cols)
      (writes : MutationContract.ArrayWrites p c ps [] .empty ts vs cols w)
      (returning : ItemsValidCore (QueryValid p c ps) p ps [] scope i.returning out rq)
      (order : ParameterOrder (tq ++ w.bounds ++ w.values ++ rq)) : Body p c ps (.insert i) out
  | common (lowered : bs.mapM binding = some binds) (last : bindingBody t = some top)
      (valid : WithContract.Valid p c ps ⟨recFlag,binds,top⟩ out uses) : Body p c ps (.common recFlag bs t) out
  | mergeWith {bindings : List WithBinding} (present : bindings ≠ []) (names : (bindings.map (·.name)).Nodup)
      (lowered : bs.mapM binding = some bindings) (last : ordinary t = some (.merge cmd))
      (environment : WellFormedEnvironment c ps) (collations : CollationEnvironment p c) (types : SupportedEnvironment c ps)
      (defs : WithContract.Bindings p c ps false [] [] bindings visible [] before)
      (merge : MutationContract.BodyValidIn p c ps visible (.merge cmd) out after)
      (order : ParameterOrder (before ++ after)) : Body p c ps (.common false bs t) out

structure Valid (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (tree : MutationTree)
    (out : List OutputColumn) : Prop where
  accepted : issue c tree = none
  body : Body p c ps tree out

structure Certificate (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv) (tree : MutationTree) where
  output : List OutputColumn
  valid : Valid p c ps tree output

theorem noResult (h : issue c t = some code) : ¬ ∃ out, Valid p c ps t out := by
  rintro ⟨out,success⟩
  rw [success.accepted] at h
  cases h

end SQLean.MutationTreeContract
