import SQLean.RoutineContract.Spec

/-! Lexical resolution for a labelled block with an inner declaration
scope. The two frames have distinct storage even when the names of their
scalars or records coincide. A checked projection uses fresh, disjoint
names for the four slots. Only the written field is used for the column
lookup, never a component of a SQL expression. -/

namespace SQLean.PLScopedDestinations
open Advanced SelectContract

structure Frame where
  scalar : PLLocalDecl
  record : Name
  seed : Advanced.Query
  columns : List Name

structure Scope where
  label : Name
  outerFrame : Frame
  innerFrame : Frame
  cursor : Option (Name × Option Bool × Advanced.Query)
  outputs : List Name

inductive Owner where
  | inner | enclosing
  deriving Repr, BEq, DecidableEq, Inhabited

structure Place where
  owner : Owner
  field : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

def Scope.frame (s : Scope) : Owner → Frame
  | .inner => s.innerFrame
  | .enclosing => s.outerFrame

def Frame.base (f : Frame) (field : Option Name) :=
  if field.isSome then f.record else f.scalar.name

def Place.name (p : Place) : Name :=
  match p.owner, p.field with
  | .inner, none => "_sqlean_local"
  | .inner, some _ => "_sqlean_record"
  | .enclosing, none => "_sqlean_outer_local"
  | .enclosing, some _ => "_sqlean_outer_record"

def Place.pair (p : Place) := (p.name,p.field)

/-- The same physical target cannot represent two different lexical slots. -/
theorem Place.unique {a b : Place} (h : a.pair = b.pair) : a = b := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    simp [pair, name] at h ⊢ <;> assumption

structure Binding where
  written : PLLoopTarget
  slot : Place

def Frame.names (f : Frame) := [f.scalar.name, f.record]

/-- A two-part occurrence can name either a scalar belonging to the
labelled block or a field of a visible record. Both interpretations
require the corresponding declaration. -/
def Binding.Resolves (s : Scope) (b : Binding) : Prop :=
  let n := (s.frame b.slot.owner).base b.slot.field
  (b.written = ⟨none,n,b.slot.field⟩ ∧
    (b.slot.owner = .inner ∨ n ∉ s.innerFrame.names)) ∨
  (b.slot.owner = .enclosing ∧
    b.written = match b.slot.field with
    | some f => ⟨some s.label,n,some f⟩
    | none => ⟨none,s.label,some n⟩)

instance (s : Scope) (b : Binding) : Decidable (Binding.Resolves s b) := by
  unfold Binding.Resolves
  infer_instance

def Binding.present (s : Scope) (b : Binding) : Bool :=
  b.slot.field.all ((s.frame b.slot.owner).columns.contains ·)

def bind? (s : Scope) (t : PLLoopTarget) : Option Binding := do
  let p : Place := match t.blockName, t.field with
    | some _, f => ⟨.enclosing,f⟩
    | none, some _ => if t.name == s.label then ⟨.enclosing,none⟩
      else ⟨if s.innerFrame.names.contains t.name then .inner else .enclosing,t.field⟩
    | none, none => ⟨if s.innerFrame.names.contains t.name then .inner else .enclosing,none⟩
  let b : Binding := ⟨t,p⟩
  guard (Binding.Resolves s b)
  return b

private def integer : Advanced.Expr → Bool
  | .literal (.int n) => decide (0 ≤ n ∧ n ≤ 2147483647)
  | _ => false

private def literals? (q : Advanced.Query) : Option (List Name) := do
  let .select sel := q.body | none
  guard (!sel.items.isEmpty && q == {body := .select {items := sel.items}})
  sel.items.mapM fun item => do
    let .expression e alias := item | none
    guard (integer e)
    return alias.getD "?column?"

private def frame? (decl : List PLDeclaration) (q : Advanced.Query) (dest : Name) : Option Frame := do
  let [.scalar d, .recordVar r] := decl | none
  guard (r == dest && r != d.name && d.type == ⟨.int,[]⟩ &&
         !d.notNull && !d.constant && d.initializer.all integer)
  let fields ← literals? q
  guard (decide fields.Nodup)
  return ⟨d,r,q,fields⟩

private def renamed (f : Frame) (owner : Owner) : List PLDeclaration :=
  [.scalar {f.scalar with name := Place.name ⟨owner,none⟩},
   .recordVar (Place.name ⟨owner,some ""⟩)]

private def Scope.opened (s : Scope) (body : PLProgram) : PLProgram :=
  let cursors := s.cursor.toList.map fun (n,scroll,q) => PLDeclaration.cursor n scroll q
  let ds := renamed s.outerFrame .enclosing ++ cursors ++ renamed s.innerFrame .inner
  .declared ds (.intoRows s.outerFrame.seed false [Place.name ⟨.enclosing,some ""⟩]
    (.intoRows s.innerFrame.seed false [Place.name ⟨.inner,some ""⟩] body)) .done

private def Scope.avoid (s : Scope) :=
  ["found","sqlstate","sqlerrm",s.label] ++ s.outerFrame.names ++ s.innerFrame.names ++
    s.outputs ++ s.cursor.toList.map Prod.fst ++
    ["_sqlean_local","_sqlean_record","_sqlean_outer_local","_sqlean_outer_record"]

private def Scope.separate (s : Scope) : Bool :=
  let reserved := ["found","sqlstate","sqlerrm","_sqlean_local","_sqlean_record",
    "_sqlean_outer_local","_sqlean_outer_record",s.label] ++ s.outputs ++ s.cursor.toList.map Prod.fst
  decide reserved.Nodup && (s.innerFrame.names ++ s.outerFrame.names).all fun n =>
    !reserved.contains n && !n.startsWith "$"

private def names (ns : List Name) : List PLLoopTarget := ns.map fun n => ⟨none,n,none⟩

private def fields (ns : List (Name × Option Name)) : List PLLoopTarget :=
  ns.map fun (n,f) => ⟨none,n,f⟩

private def targets? : PLDestination → Option (Bool × List PLLoopTarget)
  | .qualifiedInto strict ts => some (strict,ts)
  | .intoFields strict ts => some (strict,fields ts)
  | .into strict ts => some (strict,names ts)
  | _ => none

private def into (strict : Bool) (slots : List Place) : PLDestination :=
  if slots.any (·.field.isSome) then .intoFields strict (slots.map Place.pair)
  else .into strict (slots.map Place.name)

private def reads? (s : Scope) (q : Advanced.Query) : Option (List Binding × Advanced.Query) := do
  let .select sel := q.body | none
  guard (q == {body := .select {items := sel.items}} && sel.items.length == s.outputs.length)
  let bs ← sel.items.mapM fun item => do
    let .expression (.column qualifier n label) alias := item | none
    let b ← bind? s (match qualifier with
      | none => ⟨none,n,none⟩
      | some r => ⟨label,r,some n⟩)
    let val := match b.slot.field with
      | none => Advanced.Expr.column none b.slot.name none
      | some f => Advanced.Expr.column (some b.slot.name) f none
    return (b,Advanced.SelectItem.expression val alias)
  return (bs.map Prod.fst, {body := .select {items := bs.map Prod.snd}})

structure Operation where
  writes : List Binding
  relation : Option Name
  tail : PLProgram
  project : PLProgram → PLProgram

private def setValue (slot : Place) (e : Advanced.Expr) : PLProgram → PLProgram :=
  match slot.field with
  | none => .assign slot.name e
  | some n => .assignField slot.name n e

private def assign? (s : Scope) (t : PLLoopTarget) (e : Advanced.Expr) (rest : PLProgram) :
    Option Operation := do
  guard (integer e)
  let b ← bind? s t
  return ⟨[b],none,rest,setValue b.slot e⟩

/-- This projection is only used for unqualified, single-table UPDATE
with integer literal assignments. Names in its expressions must not
refer to a PL local before or after renaming. -/
private def columns? (s : Scope) (u : Advanced.Update) : Option (List Name) := do
  guard (u.schema.isNone && u.alias.isNone && u.fromSource.isNone &&
    !u.returning.isEmpty && u.assignments.all (integer ·.value))
  if let some pred := u.whereClause then
    let .binary .eq (.column none n none) e := pred | none
    guard (!s.avoid.contains n && integer e)
  u.returning.mapM fun item => do
    let .expression (.column none n none) alias := item | none
    guard (!s.avoid.contains n)
    return alias.getD n

private def update? : MutationTree → Option Advanced.Update
  | .update ⟨[table],.descendants,none⟩ sets none filter returning => do
    let assignments ← sets.mapM fun a => do
      let .single ⟨n,[]⟩ val := a | none
      return Advanced.Assignment.mk n val
    let whereClause ← match filter with
      | none => some none
      | some (.predicate e) => some (some e)
      | _ => none
    return {table,assignments,whereClause,returning}
  | _ => none

/-- Only project away a nonrecursive CTE if the final query reads all
RETURNING fields exactly once, in order, under their unique original names. -/
private def write? (s : Scope) : MutationTree → Option Advanced.Update
  | .common false [(h,tree)] (.selectQuery q none) => do
    let u ← update? tree
    let cols ← columns? s u
    guard (h.materialized.isNone && h.search.isNone && h.cycle.isNone && h.columns.isEmpty &&
      h.name != u.table && decide cols.Nodup && cols.all (!s.avoid.contains ·))
    let items := cols.map fun name => Advanced.SelectItem.expression (.column none name none) none
    guard (q == {body := .select {items,source := some (.table h.name)}})
    return u
  | tree => update? tree

private def sql? (s : Scope) (cmd : WithBody) (strict : Bool)
    (refs : List PLLoopTarget) (rest : PLProgram) : Option Operation := do
  let bindings ← refs.mapM (bind? s)
  let targets := bindings.map (·.slot)
  guard (!targets.isEmpty)
  match cmd with
  | .query q =>
    let cols ← literals? q
    guard (cols.length == targets.length)
    let proj := if targets.any (·.field.isSome) then
        PLProgram.fieldInto cmd strict (targets.map Place.pair)
      else PLProgram.intoRows q strict (targets.map Place.name)
    return ⟨bindings,none,rest,proj⟩
  | .update u =>
    let cols ← columns? s u
    guard (cols.length == targets.length)
    let proj := if targets.any (·.field.isSome) then
        PLProgram.fieldInto cmd strict (targets.map Place.pair)
      else PLProgram.mutation cmd (some (strict,targets.map Place.name))
    return ⟨bindings,some u.table,rest,proj⟩
  | _ => none

private def fetch? (s : Scope) (label name : Name) (a : PLCursorAction)
    (rest : PLProgram) : Option Operation := do
  let some (c,_,_) := s.cursor | none
  guard (label == s.label && name == c)
  let (motion,targets) ← match a with
    | .fetch m ns => some (m,names ns)
    | .fetchFields m ns => some (m,fields ns)
    | .fetchQualified m ns => some (m,ns)
    | _ => none
  guard (motion matches .first | .last | .next | .prior)
  let bs ← targets.mapM (bind? s)
  let slots := bs.map (·.slot)
  let f := if slots.any (·.field.isSome) then PLCursorAction.fetchFields motion (slots.map Place.pair)
           else .fetch motion (slots.map Place.name)
  return ⟨bs,none,rest,fun next => .cursorAction c .openCursor
    (.cursorAction c f (.cursorAction c .closeCursor next))⟩

private def diagnostics? : PLProgram → Option (Bool × List (PLLoopTarget × PLDiagnostic) × PLProgram)
  | .diagnostics a es rest => some (a,es.map (fun (n,item) => (⟨none,n,none⟩,item)),rest)
  | .diagnosticFields a es rest => some (a,es.map (fun ((n,f),item) => (⟨none,n,f⟩,item)),rest)
  | .qualifiedDiagnostics a es rest => some (a,es,rest)
  | _ => none

private def counted (s : Scope) (q : Advanced.Query) : Bool := Id.run do
  let .select sel := q.body | return false
  let some (.derived values name [col] false) := sel.source | return false
  let .values tuples := values.body | return false
  return !s.avoid.contains col && !s.avoid.contains name && !tuples.isEmpty &&
    tuples.all (fun row => row.length == 1 && row.all integer) &&
    values == {body := .values tuples} &&
    q == {body := .select {items := [.expression (.column none col none) none],source := sel.source}}

private def rowLoop? (s : Scope) (refs : List PLLoopTarget) (cmd : PLCommand)
    (args : List Advanced.Expr) (rest : PLProgram) : Option Operation := do
  guard (args.all integer && (cmd matches .template (.query _)))
  let bs ← refs.mapM (bind? s)
  let ts := bs.map (·.slot.pair)
  return ⟨bs,none,rest,.forRows none ts (.dynamic cmd args) (.skip .done)⟩

private def each? (s : Scope) (refs : List PLLoopTarget) (e : Advanced.Expr)
    (rest : PLProgram) : Option Operation := do
  let .array xs := e | none
  guard (!xs.isEmpty && xs.all integer)
  let bs ← refs.mapM (bind? s)
  return ⟨bs,none,rest,.forEachTargets none (bs.map (·.slot.pair)) 0 e (.skip .done)⟩

private def operation? (s : Scope) : PLProgram → Option Operation
  | .assign n e rest => assign? s ⟨none,n,none⟩ e rest
  | .assignField r f e rest => assign? s ⟨none,r,some f⟩ e rest
  | .assignPath ⟨l,[.field r,.field f]⟩ e rest => assign? s ⟨some l,r,some f⟩ e rest
  | .selectInto vals strict ns none rest =>
    sql? s (.query {body := .select {items := vals.map (fun e => .expression e none)}}) strict (names ns) rest
  | .intoRows q strict ns rest => sql? s (.query q) strict (names ns) rest
  | .fieldInto cmd strict ts rest => sql? s cmd strict (fields ts) rest
  | .qualifiedInto cmd strict ts rest => sql? s cmd strict ts rest
  | .mutation cmd (some (strict,ns)) rest => sql? s cmd strict (names ns) rest
  | .mutationRows tree dest rest => do
    let (strict,ts) ← targets? dest
    sql? s (.update (← write? s tree)) strict ts rest
  | .executeSQL cmd args dest rest => do
    guard (args.all integer && (cmd matches .template (.query _)))
    let (strict,ts) ← targets? dest
    let bs ← ts.mapM (bind? s)
    return ⟨bs,none,rest,.executeSQL cmd args (into strict (bs.map (·.slot)))⟩
  | .qualifiedCursor l c (.action .openCursor)
      (.qualifiedCursor l' c' (.action a) (.qualifiedCursor l'' c'' (.action .closeCursor) rest)) => do
    guard (l == l' && l == l'' && c == c' && c == c'')
    fetch? s l c a rest
  | .performRows q tail => do
    guard (counted s q)
    let (false,[(ref,.rowCount)],rest) ← diagnostics? tail | none
    let b ← bind? s ref
    let action := match b.slot.field with
      | none => PLProgram.diagnostics false [(b.slot.name,.rowCount)]
      | some _ => PLProgram.diagnosticFields false [(b.slot.pair,.rowCount)]
    return ⟨[b],none,rest,fun next => .performRows q (action next)⟩
  | .handled [] (.raiseMessage .exception msg [] .done)
      (.last [.named "raise_exception"] handler) rest => do
    let (true,[(ref,.message)],.done) ← diagnostics? handler | none
    -- The caught message is a decimal int4 with no format substitutions.
    let n ← msg.toNat?
    guard (toString n == msg && n ≤ 2147483647)
    let b ← bind? s ref
    let store := setValue b.slot (.literal (.int n)) .done
    return ⟨[b],none,rest,.handled [] (.raiseMessage .exception msg [] .done)
      (.last [.named "raise_exception"] store)⟩
  | .forExecute none ns cmd args (.skip .done) rest => rowLoop? s (names ns) cmd args rest
  | .forRows none ts (.dynamic cmd args) (.skip .done) rest => rowLoop? s (fields ts) cmd args rest
  | .forQualifiedRows none ts (.dynamic cmd args) (.skip .done) rest => rowLoop? s ts cmd args rest
  | .forEach none n 0 e (.skip .done) rest ns => each? s (names (n :: ns)) e rest
  | .forEachTargets none ts 0 e (.skip .done) rest => each? s (fields ts) e rest
  | .forQualifiedEach none ts 0 e (.skip .done) rest => each? s ts e rest
  | _ => none

/-- The projection is a typing witness. It is never used for rendering. -/
structure Plan where
  scope : Scope
  relation : Option Name
  writes : List Binding
  reads : List Binding
  projected : Routine
  body : PLProgram

/-- Isolate a missing field from an unrelated planning error. Extend only
the appropriate seed descriptor, without changing any operation or read.
This counterfactual body is used exclusively for negative judgments. -/
private def Frame.extended (f : Frame) (owner : Owner) (bs : List Binding) : Frame := Id.run do
  let .select sel := f.seed.body | return f
  let requested := (bs.filter (·.slot.owner == owner)).filterMap (·.slot.field)
  let extra := requested.eraseDups.filter (!f.columns.contains ·)
  let items := sel.items ++ extra.map fun n => Advanced.SelectItem.expression (.literal (.int 0)) (some n)
  return {f with columns := f.columns ++ extra, seed := {body := .select {items}}}

def Plan.withFields (p : Plan) : Routine :=
  let bs := p.writes ++ p.reads
  let s := {p.scope with
    innerFrame := p.scope.innerFrame.extended .inner bs
    outerFrame := p.scope.outerFrame.extended .enclosing bs}
  {p.projected with body := .plpgsql (s.opened p.body)}

def plan? (stmt : Advanced.Statement) : Option Plan := do
  let .routine r := stmt | none
  guard (r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty &&
    r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  let .table outputs := r.result | none
  guard (!outputs.isEmpty && outputs.all fun (_,ty) => ty == ⟨.int,[]⟩)
  let .plpgsql (.namedBlock label ds (.intoRows q strict [recName]
    (.declared ds' (.intoRows q' strict' [recName'] code) .done)) .done) := r.body | none
  guard (!strict && !strict')
  let (outerDecls,cursor) ← match ds with
    | [a,b,.cursor name scroll sql []] => do
      let _ ← literals? sql
      pure ([a,b],some (name,scroll,sql))
    | _ => some (ds,none)
  let s : Scope := ⟨label,← frame? outerDecls q recName,← frame? ds' q' recName',cursor,outputs.map Prod.fst⟩
  guard s.separate
  let k ← operation? s code
  guard (!k.writes.isEmpty)
  let .returnRows ret .done := k.tail | none
  let (reads,query) ← reads? s ret
  let body := k.project (.returnRows query .done)
  return ⟨s,k.relation,k.writes,reads,{r with body := .plpgsql (s.opened body)},body⟩

def Plan.refs (p : Plan) := p.writes ++ p.reads

def Plan.bound (p : Plan) (ts : Catalog) : Bool :=
  p.relation.all (fun n => ts.any (·.matchesReference n none))

def Plan.Resolved (p : Plan) : Prop :=
  ∀ b ∈ p.refs, Binding.Resolves p.scope b ∧ Binding.present p.scope b = true

instance (p : Plan) : Decidable p.Resolved := by unfold Plan.Resolved; infer_instance

structure Certificate (profile : Profile) (ts : Catalog) (stmt : Advanced.Statement) where
  plan : Plan
  source : plan? stmt = some plan
  visible : plan.bound ts = true
  bindings : plan.Resolved
  body : RoutineContract.Certificate profile ts plan.projected

theorem Certificate.labelled (c : Certificate p ts stmt) (b : Binding) (h : b ∈ c.plan.refs)
    (l : Name) (qualified : b.written.blockName = some l) :
    b.slot.owner = .enclosing ∧ l = c.plan.scope.label ∧
      ∃ field, b.slot.field = some field ∧ b.written.name = c.plan.scope.outerFrame.record ∧
        field ∈ c.plan.scope.outerFrame.columns := by
  obtain ⟨decl,present⟩ := c.bindings b h
  unfold Binding.Resolves at decl
  dsimp only at decl
  rcases decl with ⟨eq,_⟩ | ⟨owner,eq⟩
  · simp [eq] at qualified
  cases f : b.slot.field with
  | none => simp [f,eq] at qualified
  | some field =>
    simp [f,eq] at qualified
    refine ⟨owner,qualified.symm,field,rfl,?_,?_⟩
    · simp [eq,f,owner,Scope.frame,Frame.base]
    · simpa [Binding.present,f,owner,Scope.frame] using present

theorem Certificate.determined (a b : Certificate p ts stmt) : a.plan = b.plan :=
  Option.some.inj (a.source.symm.trans b.source)

inductive Refutation (profile : Profile) (ts : Catalog) (stmt : Advanced.Statement) (plan : Plan) : Prop where
  | missingRelation (source : plan? stmt = some plan) (absent : plan.bound ts = false)
  | missingField (source : plan? stmt = some plan) (visible : plan.bound ts = true)
      (absent : ∃ b ∈ plan.refs, Binding.present plan.scope b = false)
      (otherwiseValid : RoutineContract.Certificate profile ts plan.withFields)

theorem Refutation.excludes (h : Refutation p ts stmt plan) (c : Certificate p ts stmt) : False := by
  cases h with
  | missingRelation source absent =>
    have eq := Option.some.inj (source.symm.trans c.source)
    rw [eq,c.visible] at absent
    contradiction
  | missingField source _ absent _ =>
    have eq := Option.some.inj (source.symm.trans c.source)
    rw [eq] at absent
    obtain ⟨b,m,f⟩ := absent
    rw [(c.bindings b m).2] at f
    contradiction

end SQLean.PLScopedDestinations
