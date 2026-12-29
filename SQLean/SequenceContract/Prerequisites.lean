import SQLean.SequenceContract.Spec

/-! Necessary conditions for a sequence statement with no registered
sequence inventory. Lookup can fail before ALTER inspects any options.
An existence guard can skip *all* option checks. -/
namespace SQLean.SequenceContract.Prerequisites
open Advanced

inductive Defect where
  | repeated | literal | identity | owner | selfOwnership | increment | cache | sequenceType
  deriving DecidableEq, Repr

/-- Treat a possibly shadowed int2/int4/int8 optimistically. A successful
binding must be the stock integer type. The converse need not hold. -/
private def optimistic : SequenceOption → SequenceOption
  | opt@(.asNamed [n]) => ((integerAlias? n).map SequenceOption.asType).getD opt
  | opt => opt

private theorem bind_eq (s : State) (o : SequenceOption) (ok : regularOption (bindAlias s o) = true) :
    bindAlias s o = optimistic o := by
  cases o <;> try rfl
  case asNamed path =>
    match path with
    | [n] =>
      simp only [bindAlias,optimistic] at *
      split at ok
      · rename_i h; rw [ite_eq_left h]
      · contradiction
    | [] | _ :: _ :: _ => rfl

private theorem bind_all {s : State} {opts : List SequenceOption}
    (ok : (boundOptions s opts).all regularOption = true) :
    boundOptions s opts = opts.map optimistic := by
  unfold boundOptions at *
  split
  next h =>
    rw [ite_eq_left h, List.all_eq_true] at ok
    exact List.map_congr_left fun o m => bind_eq s o (ok _ (List.mem_map_of_mem m))
  next h =>
    rw [ite_eq_right h, List.all_eq_true] at ok
    conv => lhs; rw [← List.map_id opts]
    apply List.map_congr_left
    intro o m
    have good := ok o m
    cases o <;> first | rfl | contradiction

private def issue (create : Bool) : SequenceOption → Option Defect
  | .numericLiteral .. => some .literal
  -- The optimistic pass already converted int2/int4/int8. A missing
  -- name and a non-integer type give different errors but neither works.
  -- ALTER must retain its earlier target lookup diagnostic.
  | .asNamed [_] | .asInterval _ => if create then some .sequenceType else none
  | .sequenceName _ | .logged _ => some .identity
  | .ownedName [n] => if n == "none" then none else some .owner
  | _ => none

private theorem clean (create : Bool) (opts : List SequenceOption) (ok : opts.all regularOption = true) :
    opts.findSome? (issue create) = none := by
  induction opts with
  | nil => rfl
  | cons o os ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have clear : issue create o = none := by
      have h := ok.1
      cases o <;> first | rfl | contradiction
    simp [clear,ih ok.2]

private def increment (opts : List SequenceOption) :=
  opts.findSome? fun | .increment v => some v | _ => none

private def cache (opts : List SequenceOption) :=
  opts.findSome? fun | .cache v => some v | _ => none

private def validIncrement (v : Int) : Bool :=
  lower .bigint ≤ v && v ≤ upper .bigint && v != 0

private def validCache (v : Int) : Bool :=
  0 < v && v ≤ upper .bigint

private theorem numeric {opts : List SequenceOption} {old : Option Parameters}
    (legal : (parameters old opts).legal = true) :
    (increment opts).all validIncrement = true ∧ (cache opts).all validCache = true := by
  simp only [Parameters.legal, Bool.and_eq_true] at legal
  have inc : validIncrement (parameters old opts).increment = true := by
    simp only [validIncrement, Bool.and_eq_true]
    exact legal.1.1.1.1.1.1.1.1.1
  have count : validCache (parameters old opts).cache = true := by
    simp only [validCache, Bool.and_eq_true]
    exact ⟨legal.1.2,legal.2⟩
  change validIncrement ((increment opts).getD (old.getD {}).increment) = true at inc
  change validCache ((cache opts).getD (old.getD {}).cache) = true at count
  constructor
  · cases h : increment opts <;> simp [h] at inc ⊢ <;> exact inc
  · cases h : cache opts <;> simp [h] at count ⊢ <;> exact count

private def checkOptions (create : Bool) (opts : List SequenceOption) : Option Defect :=
  if ¬ (opts.map optionKey).Nodup then some .repeated
  else if !(increment opts).all validIncrement then some .increment
  else if !(cache opts).all validCache then some .cache
  else opts.findSome? (issue create)

private def selfOwned (ref : SequenceName) (req : Option (Option SequenceColumn)) : Bool :=
  req.join.any (fun c => decide (c.table = ref))

def defect (cmd : SequenceDDL) : Option Defect :=
  if cmd.conditional then none
  else if !cmd.create && selfOwned cmd.target (ownedOption cmd.options) then some .selfOwnership
  else checkOptions cmd.create (cmd.options.map optimistic)

private theorem clear (create : Bool) {opts : List SequenceOption} {s : State} {old : Option Parameters}
    (ok : (boundOptions s opts).all regularOption = true)
    (unique : ((boundOptions s opts).map optionKey).Nodup)
    (legal : (parameters old (boundOptions s opts)).legal = true) :
    checkOptions create (opts.map optimistic) = none := by
  rw [← bind_all ok]
  have nums := numeric legal
  simp [checkOptions,unique,clean create _ ok,nums.1,nums.2]

private theorem sameId {a b : NominalContract.Identity} (h : (a == b) = true) : a = b := by
  change (a.schema == b.schema && a.name == b.name) = true at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  cases a; cases b
  simp_all

/-- A table and a sequence cannot share the same identity in a legal
snapshot. Two lookups of the same reference must resolve identically. -/
private theorem differentOwner {s : State} {row : Row}
    (wf : s.legal tables = true) (bound : row ∈ s.sequences.entries)
    (found : findRelation s ref = some row.id)
    (dep : Ownership s tables row.id row.owner row.ownedBy req out) :
    selfOwned ref req = false := by
  cases dep with
  | preserve | detach => rfl
  | @attach id request _ _ resolved column =>
    suffices h : request.table ≠ ref by simp [selfOwned,h]
    intro same
    rw [same,found] at resolved
    have idEq := Option.some.inj resolved
    subst id
    simp only [referenceOK, Bool.and_eq_true] at column
    cases ht : ownerAt s row.id with
    | none => simp [ht] at column
    | some t =>
      have matchId := sameId (List.find?_some (p := fun (x : TableOwner) => x.id == row.id) ht)
      have mem : t ∈ s.sequences.tables := List.mem_of_find?_eq_some ht
      simp only [State.legal,Id.run, pure, Bool.and_eq_true,decide_eq_true_eq] at wf
      have distinct := List.nodup_append.mp wf.1.1.1.1.1.2
      exact distinct.2.2 _ (List.mem_map_of_mem bound) _ (List.mem_map_of_mem mem) matchId.symm

private theorem clearStep {s : State} (wf : s.legal tables = true)
    (step : TransitionWith grants s tables actor cmd out) : defect cmd = none := by
  cases step with
  | create _ _ _ _ _ _ _ ok unique legal _ => simp [defect,clear true ok unique legal]
  | alter _ _ found bound _ _ _ ok unique legal dep =>
    simp [defect,differentOwner wf bound found dep,clear false ok unique legal]
  | _ => rfl

theorem excludes (bad : defect cmd = some why)
    (cert : Certificate tables schemas roles types sequences cmd grants) : False := by
  rw [clearStep cert.environment cert.valid] at bad
  contradiction

/-- The two guarded outcomes have distinct lookup and privilege
requirements. Missing target metadata never establishes either outcome. -/
def Required (s : State) (actor : RoleContract.Entry) (cmd : SequenceDDL) (out : State) : Prop :=
  if cmd.create then
    creationLookupClosed s cmd.target cmd.persistence = true ∧
    ∃ id, createNamespace s cmd.target cmd.persistence = some id ∧
      createAllowed s id cmd.persistence = true ∧
      (s.types.relations.contains id = true → cmd.conditional = true ∧ out = s)
  else
    closed s cmd.target = true ∧
    ((cmd.conditional = true ∧ findRelation s cmd.target = none ∧ out = s ∧
      (missingSchema s cmd.target = true ∨ usable s cmd.target = true)) ∨
     (usable s cmd.target = true ∧ ∃ r ∈ s.sequences.entries, findRelation s cmd.target = some r.id ∧
      r.identity = false ∧ DatabaseContract.canOwn s.roles actor r.owner = true))

theorem required (cert : Certificate tables schemas roles types sequences cmd grants) :
    Required cert.before cert.actor cmd cert.output := by
  cases cert with
  | mk _ _ _ _ _ _ _ _ _ transition _ =>
    cases transition with
    | create complete found allowed fresh _ _ _ _ _ _ _ =>
      exact ⟨complete,_,found,allowed,fun used => (fresh used).elim⟩
    | «exists» complete found allowed _ => exact ⟨complete,_,found,allowed,fun _ => ⟨rfl,rfl⟩⟩
    | missingNamespace complete unknown absent _ =>
      exact ⟨complete,.inl ⟨rfl,absent,rfl,.inl unknown⟩⟩
    | missing complete usage absent _ =>
      exact ⟨complete,.inl ⟨rfl,absent,rfl,.inr usage⟩⟩
    | alter complete usage found bound ordinary owner _ _ _ _ _ =>
      exact ⟨complete,.inr ⟨usage,_,bound,found,ordinary,owner⟩⟩

end SQLean.SequenceContract.Prerequisites
