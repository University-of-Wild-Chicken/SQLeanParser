import SQLean.CopyContract.Options
import SQLean.MutationTreeContract.Spec

namespace SQLean.CopyContract
open Advanced SelectContract

structure Relation where
  schema : Name
  name : Name
  generated : List Name
  selectable : List Name
  insertable : List Name
  updatable : List Name
  deletable : Bool
  rowSecurity : Bool
  freezeEligible : Bool
  deriving Repr, BEq, Inhabited

/-- Explicit negative facts. An absent name was checked along the entire
effective path. A notFresh relation is an ordinary heap neither created
nor truncated in this subtransaction, with no earlier snapshot or portal
conflict. Omission of these facts cannot establish a failure. -/
structure Lookup where
  absentNames : List Name
  notFresh : List (Name × Name)
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  readFiles : Bool
  writeFiles : Bool
  runPrograms : Bool
  relations : List Relation
  lookup? : Option Lookup := none
  deriving Repr, BEq, Inhabited

def wellFormed (tables : Catalog) (s : State) := !s.database.isEmpty &&
  s.lookup?.all (fun l =>
    l.absentNames.Nodup && l.notFresh.Nodup &&
    l.absentNames.all (fun n => !n.isEmpty && n.utf8ByteSize < 64 &&
      !n.toList.contains '\u0000' && !tables.any (fun t => t.matchesReference n)) &&
    l.notFresh.all (fun k => s.relations.any (fun r => (r.schema,r.name) == k && !r.freezeEligible))) &&
  (s.relations.map (fun r => (r.schema,r.name))).Nodup && s.relations.all (fun r =>
    tables.any fun t => t.name == r.name && t.schema == some r.schema &&
      [r.generated,r.selectable,r.insertable,r.updatable].all (fun ns => ns.Nodup && ns.all (t.columns.map Column.name).contains))

def endpoint (s : State) (input : Bool) : CopyEndpoint → Except Error Unit
  | .program _ => if s.runPrograms then pure () else throw .privilege
  | .file f => do
    unless (if input then s.readFiles else s.writeFiles) do throw .privilege
    if !input && !f.startsWith "/" then throw .relativePath
  | .stdin | .stdout => pure ()

def resolve (ts : Catalog) (s : State) (id : ConstraintRef) : Except Error (CatalogTable × Relation) := do
  unless id.database.all (· == s.database) do throw .outside
  let [t] := ts.filter (fun t => t.matchesReference id.name id.schema) | throw .outside
  let some r := s.relations.find? (fun r => r.name == t.name && some r.schema == t.schema) | throw .outside
  return (t,r)

/-- CopyGetAttnums resolves one spelling at a time. A duplicate can
therefore precede another column's missing-name error. -/
private def listedFrom (available generated : List Name) : List Name → List Name → Except Error Unit
  | _, [] => .ok ()
  | seen, n :: ns => do
    unless available.contains n do throw .column
    if generated.contains n then throw .badReference
    if seen.contains n then throw .duplicate
    listedFrom available generated (n :: seen) ns

private def listed (names available generated : List Name) :=
  listedFrom available generated [] names

private theorem fresh_list (h : listedFrom available generated seen names = .ok ()) :
    names.Nodup ∧ ∀ n ∈ names, n ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons n ns ih =>
    simp only [listedFrom, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    repeat' first | contradiction | split at h
    all_goals
      obtain ⟨tail,fresh⟩ := ih h
      simp only [List.mem_cons, not_or] at fresh
      have distinct : n ∉ ns := fun h => (fresh n h).1 rfl
      simp_all

def selected (t : CatalogTable) (r : Relation) (input hasPred : Bool)
    (requested : List Name) : Except Error (List Name) := do
  let all := t.columns.map Column.name
  let cols := if requested.isEmpty then all.filter (fun n => !r.generated.contains n) else requested
  listed cols all r.generated
  unless cols.all (if input then r.insertable.contains else r.selectable.contains) do throw .privilege
  if input && r.rowSecurity then throw .feature
  if !input && r.rowSecurity && requested.isEmpty && !r.generated.isEmpty then throw .outside
  if hasPred && (!r.generated.isEmpty || !all.all r.selectable.contains) then throw .outside
  return cols

private def namedSource : WithBody → Option Name
  | .insert i => if i.schema.isNone then some i.table else none
  | .update u => if u.schema.isNone then some u.table else none
  | .delete d => if d.schema.isNone then some d.table else none
  | .query q => do
    guard (q.ctes.isEmpty && !q.recursive)
    let .select body := q.body | none
    let some (.table n _ _ none) := body.source | none
    return n

/-- A table COPY opens the relation and checks the named columns and
privileges before ProcessCopyOptions. A query COPY processes options
before analyzing its child. Restrict negative lookups to the backend's
explicit unqualified absence facts. -/
def prepare (ts : Catalog) (s : State) (cmd : CopyCommand) : Except Error Unit := do
  let absent := fun n => s.lookup?.any (fun l => l.absentNames.contains n)
  match cmd.subject with
  | .relation id ns =>
    if id.database.isNone && id.schema.isNone && absent id.name then throw .missingRelation
    let (t,r) ← resolve ts s id
    let _ ← selected t r cmd.fromInput cmd.predicate.isSome ns
    pure ()
  | .statement body =>
    if !cmd.fromInput && cmd.predicate.isNone && (options false cmd.options).isOk &&
        (namedSource body).any absent then throw .missingRelation
  | _ => pure ()

/-- Check FREEZE after forced-column lookup. Without positive eligibility
or an observed heap lifecycle, the caller still needs another fact. -/
def freezeCheck (s : State) (r : Relation) (o : Options) (input : Bool) : Except Error Unit := do
  if input && o.freeze && !r.freezeEligible then
    if s.lookup?.any (fun l => l.notFresh.contains (r.schema,r.name)) then throw .notFresh
    throw .outside

def forceColumns (opts : Options) (available requested : List Name) : Except Error Unit := do
  for xs in [opts.forceQuote,opts.forceNull,opts.forceNotNull] do
    listed xs available []
    unless xs.all requested.contains do throw .badReference

def projections (ns : List Name) := ns.map (fun n => Advanced.SelectItem.expression (.column none n) none)

/-- Every referenced ordinary table is drawn from this closed catalog. A
    whole-catalog grant is a sufficient condition for arbitrary nested reads. -/
def queryAccess (ts : Catalog) (s : State) (cmd : WithBody) : Bool :=
  ts.all fun t => s.relations.any fun r =>
    r.name == t.name && some r.schema == t.schema &&
    (t.columns.map Column.name).all r.selectable.contains && match cmd with
      | .query _ => true
      | .insert i => !t.matchesReference i.table i.schema ||
        ((t.columns.map Column.name).all r.insertable.contains && i.onConflict.isNone && r.generated.isEmpty)
      | .update u => !t.matchesReference u.table u.schema ||
        u.assignments.all (fun a => r.updatable.contains a.column && !r.generated.contains a.column)
      | .delete d => !t.matchesReference d.table d.schema || r.deletable

def returnsRows (cmd : WithBody) (cols : List OutputColumn) : Bool :=
  (cmd matches .query _) || !cols.isEmpty

/-- The outer write still resolves against base relations when a CTE
shadows a table name. Do not infer a physical binding for a SELECT. -/
def writeName : MutationTree → Option (Name × Option Name)
  | .common _ _ body => writeName body
  | .insert cmd => MutationTreeContract.relationName cmd.target.path
  | .update t .. | .delete t .. | .merge t .. => MutationTreeContract.relationName t.path
  | _ => none

def writeBound (ts : Catalog) (tree : MutationTree) : Bool :=
  (writeName tree).all fun (n,ns) => ts.any (·.matchesReference n ns)

def producesRows : MutationTree → Bool
  | .common _ _ body => producesRows body
  | .insert i => !i.returning.isEmpty
  | .update _ _ _ _ ret | .delete _ _ _ ret => !ret.isEmpty
  | .selectQuery _ none | .derivedRange .. => true
  | _ => false

/-- Sufficient privileges for all writes, including those inside CTEs.
A smaller grant may also work and needs a finer column analysis. -/
def writeAccess (ts : Catalog) (s : State) : Bool :=
  ts.all fun t => s.relations.any fun r =>
    r.name == t.name && some r.schema == t.schema && !r.rowSecurity &&
    r.generated.isEmpty && r.deletable && t.columns.all fun c =>
      r.selectable.contains c.name && r.insertable.contains c.name && r.updatable.contains c.name

inductive Transfer (p : Profile) (ts : Catalog) (s : State) (opts : Options) :
    CopySubject → Bool → Option Advanced.Expr → List OutputColumn → Prop where
  | relation {id : ConstraintRef} {w : Option Advanced.Expr} (target : resolve ts s id = .ok (t,r)) (cols : selected t r input w.isSome requested = .ok names)
      (forced : forceColumns opts (t.columns.map Column.name) names = .ok ())
      (freeze : freezeCheck s r opts input = .ok ())
      (source : SourceValid p ts [] [] (some (.table id.name none [] id.schema)) scope [])
      (filter : PredicateValidCore NoSubqueries p [] [] scope w [])
      (fields : ItemsValidCore NoSubqueries p [] [] scope (projections names) output []) :
      Transfer p ts s opts (.relation id requested) input w output
  | query (access : queryAccess ts s cmd = true) (valid : WithContract.BodyValid p ts [] [] cmd output []) (returns : returnsRows cmd output = true)
      (forced : forceColumns opts (output.map OutputColumn.name) (output.map OutputColumn.name) = .ok ()) :
      Transfer p ts s opts (.statement cmd) false none output
  | mutation (access : writeAccess ts s = true) (bound : writeBound ts tree = true)
      (valid : MutationTreeContract.Valid p ts [] tree output) (rows : producesRows tree = true)
      (forced : forceColumns opts (output.map OutputColumn.name) (output.map OutputColumn.name) = .ok ()) :
      Transfer p ts s opts (.mutation tree) false none output

structure Certificate (p : Profile) (ts : Catalog) (state : Option State) (cmd : CopyCommand) where
  inventory : State
  format : Options
  columns : List OutputColumn
  supplied : state = some inventory
  environment : WellFormedEnvironment ts [] ∧ SupportedEnvironment ts [] ∧ CollationEnvironment p ts
  catalog : wellFormed ts inventory = true
  channel : endpoint inventory cmd.fromInput cmd.endpoint = .ok ()
  preparation : prepare ts inventory cmd = .ok ()
  settings : options cmd.fromInput cmd.options = .ok format
  transfer : Transfer p ts inventory format cmd.subject cmd.fromInput cmd.predicate columns

theorem preparation_excludes (rejected : prepare ts s cmd = .error issue)
    (c : Certificate p ts (some s) cmd) : False := by
  have h := c.preparation
  rw [← Option.some.inj c.supplied] at h
  rw [rejected] at h
  contradiction

theorem freeze_excludes {id : ConstraintRef} {w : Option Advanced.Expr} (resolved : resolve ts s id = .ok (t,r))
    (rejected : freezeCheck s r opts input = .error issue)
    (transfer : Transfer p ts s opts (.relation id ns) input w output) : False := by
  cases transfer with
  | relation target _ _ freeze _ _ _ =>
    rw [resolved] at target
    cases target
    rw [rejected] at freeze
    contradiction


private theorem columns_unique (h : selected t r input pred requested = .ok names) :
    requested.Nodup := by
  by_cases empty : requested = []
  · simp [empty]
  have nonempty : requested.isEmpty = false := by simpa using empty
  cases result : listed requested (t.columns.map Column.name) r.generated with
  | ok u => cases u; exact (fresh_list result).1
  | error => simp [selected, nonempty, result, Bind.bind, Except.bind] at h

private def hasReturning : WithBody → Bool
  | .query _ => true
  | .insert i => !i.returning.isEmpty
  | .update u => !u.returning.isEmpty
  | .delete d => !d.returning.isEmpty

private theorem nonempty_items (h : ItemsValidCore sub p ps env scope items cols args)
    (got : (!cols.isEmpty) = true) : (!items.isEmpty) = true := by
  cases h <;> simp_all

private theorem physical_items (h : MutationContract.DeleteColumns p ts ps env scope items cols args)
    (got : (!cols.isEmpty) = true) : (!items.isEmpty) = true := by
  cases h <;> simp_all

private theorem result_required (h : WithContract.BodyValid p ts [] [] body cols args)
    (rows : returnsRows body cols = true) : hasReturning body = true := by
  cases h with
  | query | projectSet => rfl
  | insert v | update v | delete v =>
    cases v
    all_goals
      rename_i result
      first | exact nonempty_items result rows | exact physical_items result rows

private def permitsPredicate : Option Advanced.Expr → Bool
  | some .setToDefault => false
  | _ => true

private theorem predicate_allowed (typed : PredicateValidCore NoSubqueries p [] [] scope w uses) :
    permitsPredicate w = true := by
  match w with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    cases typed with
    | booleanInput h | present h => cases h <;> contradiction

def subjectOK : CopySubject → Bool → Option Advanced.Expr → Bool
  | .relation _ names, _, w => decide names.Nodup && permitsPredicate w
  | .statement body, false, none => hasReturning body
  | .mutation tree, false, none => producesRows tree
  | _, _, _ => false

theorem subject_ok (step : Transfer p ts s opts subj input pred cols) :
    subjectOK subj input pred = true := by
  cases step with
  | relation _ selected _ _ _ checked _ =>
    simp [subjectOK, columns_unique selected, predicate_allowed checked]
  | query _ body rows _ => exact result_required body rows
  | mutation _ _ _ rows _ => exact rows

def validDestination (cmd : CopyCommand) : Bool :=
  match cmd.endpoint with
  | .file path => cmd.fromInput || path.startsWith "/"
  | _ => true

theorem destination_ok (step : endpoint s cmd.fromInput cmd.endpoint = .ok ()) :
    validDestination cmd = true := by
  unfold validDestination
  cases ep : cmd.endpoint <;> try rfl
  rw [ep] at step
  simp only [endpoint, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    pure, Except.pure] at step
  repeat' first | contradiction | split at step
  all_goals simp_all

def validOptions (cmd : CopyCommand) : Bool :=
  match options cmd.fromInput cmd.options with
  | .ok _ | .error .outside => true
  | _ => false

def feasible (cmd : CopyCommand) : Bool :=
  validOptions cmd && validDestination cmd && subjectOK cmd.subject cmd.fromInput cmd.predicate

theorem excludes (bad : feasible cmd = false) : ¬ Nonempty (Certificate p ts state cmd) := by
  rintro ⟨c⟩
  simp [feasible, validOptions, c.settings, destination_ok c.channel, subject_ok c.transfer] at bad

/-- A protocol query over a closed empty table list does not consult
relation privileges. Only the explicit absence check in prepare could
use a lookup, so exclude a named source. -/
def independent : CopyCommand → Bool
  | ⟨.statement (.query q),false,.stdin,_,none⟩
  | ⟨.statement (.query q),false,.stdout,_,none⟩ => (namedSource (.query q)).isNone
  | _ => false

private theorem moved (h : independent cmd = true)
    (step : Transfer p [] s opts cmd.subject cmd.fromInput cmd.predicate cols) :
    Transfer p [] other opts cmd.subject cmd.fromInput cmd.predicate cols := by
  cases cmd with
  | mk subject input channel options pred =>
    simp only [independent] at h
    split at h <;> try contradiction
    all_goals
      rename_i eq
      cases eq
      cases step with
      | query _ valid returns forced => exact .query rfl valid returns forced

private theorem channel_ok (h : independent cmd = true) (s : State) :
    endpoint s cmd.fromInput cmd.endpoint = .ok () ∧ prepare [] s cmd = .ok () := by
  cases cmd with
  | mk subject input channel options pred =>
    simp only [independent] at h
    split at h <;> try contradiction
    all_goals
      rename_i eq
      cases eq
      simp only [Option.isNone_iff_eq_none] at h
      simp [endpoint,prepare,h]
      rfl

/-- The same format and output derivation work for every admissible
privilege inventory, including one that denies all server file access. -/
def Certificate.transport (c : Certificate p [] initial cmd)
    (h : independent cmd = true) (s : State) (wf : wellFormed [] s = true) :
    Certificate p [] (some s) cmd :=
  ⟨s,c.format,c.columns,rfl,c.environment,wf,(channel_ok h s).1,(channel_ok h s).2,
   c.settings,moved h c.transfer⟩

/-! A COPY certificate requires a relation descriptor for the named table,
for a mutation target and for each ordinary source of a query. The
inversions below deliberately stop at a WITH boundary. A CTE can bind a
name even when no physical table by that name exists. -/
namespace Required

def Binds (n : Name) (ns : Option Name) (ts : Catalog) :=
  ∃ t ∈ ts, t.matchesReference n ns = true

def Source (f : Option Advanced.From) (ts : Catalog) :=
  ∃ p ps scope uses, SourceValid p ts ps [] f scope uses

inductive Read (q : Advanced.Query) (ts : Catalog) : Prop where
  | query (ok : QueryValid p ts ps [] q cols uses)
  | operand (ok : SetOperandValid p ts ps [] q inputs uses)
  | projection (ok : SetReturningContract.Valid p ts ps [] q cols uses)

def Subject (subj : CopySubject) (ts : Catalog) :=
  ∃ p s opts input pred cols, Transfer p ts s opts subj input pred cols

theorem table (h : Source (some (.table n a aliases ns)) ts) : Binds n ns ts := by
  obtain ⟨_,_,_,_,h⟩ := h
  cases h with
  | table _ mem found | tableRenamed _ mem found => exact ⟨_,mem,found⟩
  | cte found => cases found

theorem select {s : Advanced.Select}
    (h : Read ⟨.select s,[],false,ord,lim,off,locks,first⟩ ts) : Source s.source ts := by
  cases h with
  | query ok | operand ok =>
    cases ok with
    | basic _ defs fromSource =>
      cases defs
      exact ⟨_,_,_,_,fromSource⟩
    | recursiveWith ne => exact False.elim (ne rfl)
  | projection ok =>
    cases ok with
    | select _ src => exact ⟨_,_,_,_,src⟩

theorem set {l r : Advanced.Query}
    (h : Read ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ ts) : Read l ts ∧ Read r ts := by
  have ordinary : ∃ p ps cols uses, QueryValid p ts ps [] ⟨.set op all l r,[],false,ord,lim,off,locks,first⟩ cols uses := by
    cases h with
    | query ok => exact ⟨_,_,_,_,ok⟩
    | operand ok =>
      cases ok with
      | set full => exact ⟨_,_,_,_,full⟩
      | recursiveWith ne => exact False.elim (ne rfl)
    | projection ok => cases ok
  obtain ⟨_,_,_,_,ok⟩ := ordinary
  cases ok with
  | set _ defs left right =>
    cases defs
    exact ⟨.operand left,.operand right⟩
  | recursiveWith ne => exact False.elim (ne rfl)

theorem commaProduct (h : Source (some (.join .cross l r .comma)) ts) :
    Source (some (.join .cross l r .none)) ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | comma product => exact ⟨_,_,_,_,product⟩

theorem joined {cond : Advanced.JoinCondition} (present : cond ≠ Advanced.JoinCondition.none)
    (explicit : cond ≠ .comma)
    (h : Source (some (.join kind l r cond)) ts) : Source (some l) ts ∧ Source (some r) ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | on left right | «using» left right | natural left right =>
    exact ⟨⟨_,_,_,_,left⟩,⟨_,_,_,_,right⟩⟩
  | _ => contradiction

/-- For these cross joins neither implicit function lateralization nor
the special XMLTABLE rules can change how the sides are analyzed. -/
def independentSide : Advanced.From → Bool
  | .table .. | .derived .. | .derivedAnonymous .. | .decorated .. => true
  | .join _ _ _ (.on _) | .join _ _ _ (.using _) | .join _ _ _ .natural => true
  | _ => false

theorem crossed (ok : independentSide r = true)
    (h : Source (some (.join .cross l r .none)) ts) : Source (some l) ts ∧ Source (some r) ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | cross left right => exact ⟨⟨_,_,_,_,left⟩,⟨_,_,_,_,right⟩⟩
  | xmlTableNested tail => cases tail <;> contradiction
  | _ => contradiction

/-- A function on the right may depend on the left scope. The left
input still needs its own source derivation. -/
def functionSide : Advanced.From → Bool
  | .functionTable .. | .rangeFunction .. | .xmlTable .. => true
  | _ => false

theorem functionLeft (ok : functionSide r = true)
    (h : Source (some (.join .cross l r .none)) ts) : Source (some l) ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | cross left | xmlTableCross left | functionTableCross left | functionSingleCross left =>
    exact ⟨_,_,_,_,left⟩
  | xmlTableNested tail earlier =>
    cases tail with
    | last => exact ⟨_,_,_,_,earlier⟩
    | nested => contradiction

theorem crossTable
    (h : Source (some (.join .cross l (.table n a cols ns) .none)) ts) :
    Source (some l) ts ∧ Source (some (.table n a cols ns)) ts :=
  crossed rfl h

theorem inherited (h : Source (some (.decorated (.table n a cols ns) (.inheritance only) [])) ts) :
    Binds n ns ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | inheritance raw => exact table ⟨_,_,_,_,raw⟩

theorem derived (h : Source (some (.derived q a cols lateral)) ts) : Read q ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | derived ok => exact .query ok

theorem anonymous (h : Source (some (.derivedAnonymous q lateral)) ts) : Read q ts := by
  obtain ⟨_,_,_,_,src⟩ := h
  cases src with
  | derivedAnonymous ok => exact .query ok

theorem relation {id : ConstraintRef} (h : Subject (.relation id ns) ts) : Binds id.name id.schema ts := by
  obtain ⟨_,_,_,_,_,_,step⟩ := h
  cases step with
  | relation _ _ _ _ src => exact table ⟨_,_,_,_,src⟩

theorem statement (h : Subject (.statement (.query q)) ts) : Read q ts := by
  obtain ⟨_,_,_,_,_,_,step⟩ := h
  cases step with
  | query _ ok =>
    cases ok with
    | query body => exact .query body
    | projectSet body => exact .projection body

def WriteTarget (body : WithBody) (ts : Catalog) :=
  match body with
  | .query _ => True
  | .insert i => Binds i.table i.schema ts
  | .update u => Binds u.table u.schema ts
  | .delete d => Binds d.table d.schema ts

private theorem mutation (ok : WithContract.BodyValid p ts [] [] body cols args) :
    WriteTarget body ts := by
  cases ok with
  | query | projectSet => trivial
  | insert v =>
    cases v with
    | insert _ target => exact table ⟨_,_,_,_,target⟩
  | update v =>
    cases v with
    | update target => exact table ⟨_,_,_,_,target⟩
  | delete v =>
    cases v with
    | delete target | deletePhysical target => exact table ⟨_,_,_,_,target⟩

theorem writes (h : Subject (.statement body) ts) :
    WriteTarget body ts := by
  obtain ⟨_,_,_,_,_,_,step⟩ := h
  cases step with
  | query _ ok => exact mutation ok

theorem written (path : writeName tree = some (n,ns))
    (h : Subject (.mutation tree) ts) : Binds n ns ts := by
  obtain ⟨_,_,_,_,_,_,step⟩ := h
  cases step with
  | mutation _ bound =>
    unfold writeBound at bound
    rw [path] at bound
    exact List.any_eq_true.mp bound

end Required

end SQLean.CopyContract
