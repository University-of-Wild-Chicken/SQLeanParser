import SQLean.InitialCatalog.SignatureRegistration
import SQLean.PLpgSQL.ArgumentInvocation
import SQLean.PLpgSQL.CompositeReturn
import SQLean.PLpgSQL.InputBinding

/-! Supply a standalone composite for the missing first parameter. Each
registration uses the original declaration and a fresh catalog. Both
physical layouts use the field names recovered from the same typed body. -/
namespace SQLean.PLpgSQL.CompositeArgument
open Advanced InitialCatalog LanguageRoutineContract PostgresScript.PLDefinition
open CompositeTransfer CompositeArithmetic

variable {src : String} {r : Routine}

def shape : Plan → SignatureRegistration.Shape
  | .state _ (.transition ..) => ([17000,23],17000,false)
  | .state _ (.finish ..) => ([17000],23,false)
  | .predicate .. => ([17000],16,false)

private def absent (s : State) (n : Name) : Bool :=
  !s.types.any (·.name == n) && !s.existing.any (·.name == n) &&
    s.visibleRelations.any (fun rels => !rels.any (·.2 == n))

private def safe (s : State) (r : Routine) (p : Plan) : Bool :=
  s.searchPath == ["pg_catalog","public"] && s.closedTypes && s.creationSchema == "public" &&
  SignatureRegistration.installationNames r p.target &&
  absent s r.name && absent s p.target && absent s ("_" ++ p.target) &&
  !p.fields.isEmpty && p.fields.Nodup &&
  p.fields.all (fun n => RuntimeSQL.simpleIdentifier n && ScanTransfer.ordinary p.target n)

def fields (order : List Name) : CompositeReturn.Attributes := order.map (·,23)

/-- Resolve the actual first argument using the same descriptor as the
invocation decoder. This supplies a row type, with no relation contents. -/
def resolves? (r : Routine) (p : Plan) (order : List Name) :
    Option RoutineContract.CompositeArguments.Row := do
  let arg ← r.arguments.head?
  let sc : RowInvocation.Scenario := {fields := order.map (·,.int32)}
  RoutineContract.CompositeArguments.resolveRow? false (sc.types p.target) arg

def descriptor (p : Plan) (order : List Name) : RoutineContract.CompositeArguments.Row :=
  ⟨⟨some "public",p.target⟩,order.map fun n => ⟨n,⟨.int32,true⟩,none⟩⟩

variable {bad : SignatureObligation.Rejected src r} {header : InputBinding.Header bad}
  {p : Plan} {order : List Name}

structure Installed {bad : SignatureObligation.Rejected src r} (header : InputBinding.Header bad)
    (p : Plan) (order : List Name) where
  outer : Advanced.parse src = .ok (.routine r)
  state : State
  projected : state = CompositeReturn.project bad.initial p.target (fields order)
  resolved : resolves? r p order = some (descriptor p order)
  filled : InputBinding.Filled header state
  oid : filled.oid = 17000
  integer : typeOid state ⟨.int,[]⟩ = .ok 23
  companion : typeOid state ⟨.array (.named none p.target),[]⟩ = .ok 17001
  enabled : state.checkFunctionBodies = true
  registered : RegisteredPL src r (some state)
  accepted : registerPL src r (some state) [] 1024 outer = .ok registered
  language : registered.registration.certificate.lang.name = "plpgsql"
  destination : registered.registration.certificate.row.schema = "public"
  nonStrict : registered.registration.certificate.row.strict = false
  signature : SignatureRegistration.rowShape registered.registration.certificate.row = shape p

theorem Installed.compiles (i : Installed header p order) :
    Nonempty (StoredPLDefinition src r bad.decl (some i.state)
      i.registered.registration.certificate.row.source) := by
  rw [Option.some.inj (bad.read.symm.trans i.registered.header)]
  apply i.registered.compiled
  rw [← Option.some.inj i.registered.registration.supplied]
  exact i.enabled

theorem Installed.declaration (i : Installed header p order) :
    i.state.declarationRelations.head? = some ⟨"public",p.target,17000,fields order⟩ := by
  rw [i.projected]
  rfl

theorem Installed.aligned (i : Installed header p order) :
    header.plan.apply 17000 = shape p := by
  have linked := i.filled.linked
  rw [i.oid,Option.some.inj i.registered.registration.supplied,
    Option.some.inj (bad.read.symm.trans i.registered.header),
    i.registered.registration.certificate.types] at linked
  exact (Except.ok.inj linked).symm.trans i.signature

def invocation (q : CompositeTransfer.Projection r) : ArgumentInvocation.Certificate r :=
  .composite q (fun _ _ h => h.total)

structure Certificate (src : String) (r : Routine) where
  stock : SignatureObligation.Rejected src r
  header : InputBinding.Header stock
  body : CompositeTransfer.Projection r
  selected : project? r = some body
  invoked : ArgumentInvocation.check? r body.plan.pending = some (invocation body)
  target : header.plan.target = body.plan.target
  ordinary : safe stock.initial r body.plan = true
  displayed : Installed header body.plan body.plan.fields
  reversed : Installed header body.plan body.plan.fields.reverse

def Certificate.entry (c : Certificate src r) := invocation c.body

theorem Certificate.unavailable (c : Certificate src r) :
    ¬ Nonempty (RegisteredPL src r (some c.stock.initial)) := by
  rintro ⟨p⟩
  have fail := c.stock.rejected
  rw [Option.some.inj p.registration.supplied,Option.some.inj (c.stock.read.symm.trans p.header),
    p.registration.certificate.types] at fail
  contradiction

/-- Decode nullable cells by name for a specific physical layout. SQL
NULL at the row level is represented by all NULL cells. -/
def rowOf (order : List Name) (cells : Name → Option Int) : Row :=
  order.map fun n => (n,.number .i4 (cells n))

theorem lookup (cells : Name → Option Int) (member : n ∈ order) :
    (rowOf order cells).lookup n = some (.number .i4 (cells n)) := by
  induction order with
  | nil => contradiction
  | cons a rest ih =>
    by_cases same : n = a
    · subst a
      simp [rowOf]
    · have hit := ih (List.mem_cons.mp member |>.resolve_left same)
      simp [rowOf,List.lookup,show (n == a) = false from by simp [same]] at hit ⊢
      exact hit

theorem Certificate.byName (c : Certificate src r) (cells : Name → Option Int)
    (member : n ∈ c.body.plan.fields) :
    (rowOf c.body.plan.fields cells).lookup n = some (.number .i4 (cells n)) ∧
    (rowOf c.body.plan.fields.reverse cells).lookup n = some (.number .i4 (cells n)) :=
  ⟨lookup cells member,lookup cells (List.mem_reverse.mpr member)⟩

/-- Guards on typed values before physical layout. The sum bounds apply
only to an update. An all-NULL state instead takes the initializer. -/
def Guard (p : Plan) (cells : Name → Option Int) (arg : Option Int) : Prop :=
  (∀ n ∈ p.fields, (cells n).all Width.i4.fits) ∧
  match p with
  | .state _ (.transition a b) =>
    (∀ z, arg = some z → Width.i4.fits z) ∧
    ∀ z, arg = some z → allNull (rowOf [a,b] cells) = false →
      ((cells a).map (· + z)).all Width.i4.fits ∧ ((cells b).map (· + 1)).all Width.i4.fits
  | .state _ (.finish a (some b)) =>
    arg = none ∧ ∀ i j, cells a = some i → cells b = some j → j ≠ 0 ∧ Width.i4.fits (i.tdiv j)
  | .state _ (.finish _ none) | .predicate .. => arg = none

theorem Guard.admitted (guarded : Guard p cells arg)
    (arranged : order = p.fields ∨ order = p.fields.reverse) :
    ArgumentInvocation.Admitted p (rowOf order cells) arg := by
  have get : ∀ n ∈ p.fields, (rowOf order cells).lookup n = some (.number .i4 (cells n)) := by
    intro n member
    apply lookup
    rcases arranged with rfl | rfl
    · exact member
    · exact List.mem_reverse.mpr member
  have same : allNull (rowOf order cells) = allNull (rowOf p.fields cells) := by
    rcases arranged with rfl | rfl
    · rfl
    · simp [rowOf,allNull]
  obtain ⟨fits,op⟩ := guarded
  cases p with
  | predicate _ a _ =>
    change arg = none at op
    subst arg
    exact .compare (get a (by simp [Plan.fields]))
  | state _ action =>
    cases action with
    | transition a b =>
      exact .transition (get a (by simp [Plan.fields])) (get b (by simp [Plan.fields]))
        op.1 (fun z hz active => op.2 z hz (same.symm.trans active))
    | finish a b =>
      cases b with
      | some b =>
        obtain ⟨rfl,safe⟩ := op
        exact .divide (get a (by simp [Plan.fields])) (get b (by simp [Plan.fields])) safe
      | none =>
        change arg = none at op
        subst arg
        exact .narrow (get a (by simp [Plan.fields])) (fits a (by simp [Plan.fields]))

theorem Guard.null (p : Plan) : Guard p (fun _ => none) none := by
  refine ⟨fun _ _ => rfl,?_⟩
  cases p with
  | predicate => rfl
  | state _ action =>
    cases action with
    | transition => exact ⟨fun _ h => by contradiction,fun _ h => by contradiction⟩
    | finish _ b =>
      cases b with
      | some => exact ⟨rfl,fun _ _ h => by contradiction⟩
      | none => rfl

/-- The entry certificate applies to this precise projection, including
its field operands and comparison threshold. No other result or error
can occur for an admitted row and scalar input. -/
theorem Certificate.exact (c : Certificate src r) (row : Row) (arg : Option Int)
    (h : ArgumentInvocation.Admitted c.body.plan row arg) :
    ∃ x, ∀ out, Execution c.body.plan row arg out ↔ out = .ok x := by
  obtain ⟨x,run⟩ := h.total
  exact ⟨x,fun _ => ⟨fun other => other.unique run,fun eq => eq.symm ▸ run⟩⟩

/-- Every input meeting the arithmetic guards has a unique successful
execution in both installations, including the all-NULL input. -/
theorem Certificate.both (c : Certificate src r) (guarded : Guard c.body.plan cells arg) :
    ∀ order, order = c.body.plan.fields ∨ order = c.body.plan.fields.reverse →
      Nonempty (Installed c.header c.body.plan order) ∧
      ∃ x, ∀ out, Execution c.body.plan (rowOf order cells) arg out ↔ out = .ok x := by
  intro order arranged
  refine ⟨?_,c.exact _ _ (guarded.admitted arranged)⟩
  rcases arranged with rfl | rfl
  · exact ⟨c.displayed⟩
  · exact ⟨c.reversed⟩

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def install? (outer : Advanced.parse src = .ok (.routine r))
    {bad : SignatureObligation.Rejected src r} (h : InputBinding.Header bad)
    (p : Plan) (order : List Name) : Option (Installed h p order) := do
  let s := CompositeReturn.project bad.initial p.target (fields order)
  let ⟨resolved⟩ ← requireProof (resolves? r p order = some (descriptor p order))
  let filled ← InputBinding.fill? h s
  let ⟨oid⟩ ← requireProof (filled.oid = 17000)
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  match integer : typeOid s ⟨.int,[]⟩, arr : typeOid s ⟨.array (.named none p.target),[]⟩ with
  | .ok 23, .ok 17001 =>
    match reg : registerPL src r (some s) [] 1024 outer with
    | .ok registered =>
      let row := registered.registration.certificate.row
      let ⟨lang⟩ ← requireProof (registered.registration.certificate.lang.name = "plpgsql")
      let ⟨dest⟩ ← requireProof (row.schema = "public")
      let ⟨nonStrict⟩ ← requireProof (row.strict = false)
      let ⟨sig⟩ ← requireProof (SignatureRegistration.rowShape row = shape p)
      return ⟨outer,s,rfl,resolved,filled,oid,integer,arr,enabled,registered,reg,lang,dest,nonStrict,sig⟩
    | .error _ => none
  | _, _ => none

private theorem alignedEntry {q : CompositeTransfer.Projection r} {e : ArgumentInvocation.Certificate r}
    (noDomain : DomainCalls.project? r = none) (noScalar : ScalarCalls.project? r = none)
    (selected : project? r = some q)
    (checked : ArgumentInvocation.check? r q.plan.pending = some e) : e = invocation q := by
  unfold ArgumentInvocation.check? at checked
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp checked
  simp only [noDomain,noScalar] at rest
  obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp rest
  have same := Option.some.inj (hv.symm.trans selected)
  subst v
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  exact (Option.some.inj done).symm

private def certifyRoutine? (outer : Advanced.parse src = .ok (.routine r)) :
    Option (Certificate src r) := do
  let ⟨q,selected⟩ ← (project? r).attach
  let ⟨_,checked⟩ ← (ArgumentInvocation.check? r q.plan.pending).attach
  match hd : DomainCalls.project? r, hs : ScalarCalls.project? r with
  | none, none =>
    have invoked := checked.trans (congrArg some (alignedEntry hd hs selected checked))
    let bad ← SignatureObligation.refusal? src r
    let h ← InputBinding.header? bad
    let ⟨target⟩ ← requireProof (h.plan.target = q.plan.target)
    let ⟨ordinary⟩ ← requireProof (safe bad.initial r q.plan = true)
    let first ← install? outer h q.plan q.plan.fields
    let second ← install? outer h q.plan q.plan.fields.reverse
    return ⟨bad,h,q,selected,invoked,target,ordinary,first,second⟩
  | _, _ => none

def certify? (src : String) : Option (Σ r : Routine, Certificate src r) := do
  match outer : Advanced.parse src with
  | .ok (.routine r) => return ⟨r,← certifyRoutine? outer⟩
  | _ => none

def Certificate.conditions (c : Certificate src r) : List String :=
  c.entry.conditions ++ [
    "The first parameter type is missing in the fresh catalog, so CREATE fails with 42704. A separate installation checks the same declaration with check_function_bodies enabled.",
    "Supply the standalone public composite with exactly the displayed nullable int4 fields in that order and its array. Keep the descriptor fixed through the call. A NULL composite supplies NULL for each field."]

end SQLean.PLpgSQL.CompositeArgument
