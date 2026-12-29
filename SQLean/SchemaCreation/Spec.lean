import SQLean.SchemaContract.Spec

/-! A symbolic namespace effect for a standalone CREATE SCHEMA without
children. The binding does not close the role or namespace inventory.
It is interpreted against every completion of that missing information. -/
namespace SQLean.SchemaCreation
open Advanced SchemaContract

inductive Owner where
  | named (role : Name)
  | implicitCurrent | currentRole | currentUser | sessionUser
  deriving DecidableEq, Repr

def Owner.resolve (o : Owner) (ctx : Context) : Name :=
  match o with
  | .named n => n
  | .sessionUser => ctx.sessionUser
  | _ => ctx.currentUser

structure Plan where
  name : Option Name
  owner : Owner
  guarded : Bool
  deriving DecidableEq, Repr

def Plan.target (p : Plan) (ctx : Context) := p.name.getD (p.owner.resolve ctx)

def Plan.vacant (p : Plan) (ctx : Context) : Bool :=
  decide (p.target ctx ∉ ctx.namespaces.map NamespaceEntry.name)

def Plan.after (p : Plan) (ctx : Context) :=
  if p.vacant ctx then ⟨p.target ctx,p.owner.resolve ctx⟩ :: ctx.namespaces
  else ctx.namespaces

/-- The remaining environment premises. Only an implicit schema name
requires a runtime prefix check. Even an occupied IF NOT EXISTS target
requires the requested owner to exist and the actor to have privileges. -/
structure Requirements (p : Plan) (ctx : Context) : Prop where
  inventory : ctx.wellFormed = true
  known : p.owner.resolve ctx ∈ ctx.roles
  database : ctx.databaseCreate = true
  authorization : p.owner.resolve ctx = ctx.currentUser ∨ p.owner.resolve ctx ∈ ctx.settableRoles
  dynamicName : p.name = none → (p.owner.resolve ctx).startsWith "pg_" = false
  available : p.guarded = true ∨ p.vacant ctx = true

def legalName (n : Name) := catalogName n && !n.startsWith "pg_"

/-- Bindings and admissibility are static. An inhabited successful
creation branch rules out vacuous certificates for impossible headers. -/
structure Certificate (cmd : CreateSchema) where
  plan : Plan
  assigned : ∀ ctx, roleOf ctx cmd = some (plan.owner.resolve ctx)
  target : ∀ ctx, schemaName cmd (plan.owner.resolve ctx) = plan.target ctx
  guarded : cmd.ifNotExists = plan.guarded
  legal : ∀ n ∈ plan.name, legalName n = true
  realizable : ∃ ctx, Requirements plan ctx ∧ plan.vacant ctx = true

theorem Certificate.eligible (c : Certificate cmd) (h : Requirements c.plan ctx) :
    Eligible ctx cmd (c.plan.owner.resolve ctx) := by
  have clean : legalName (c.plan.target ctx) = true := by
    unfold Plan.target
    cases e : c.plan.name with
    | some n => exact c.legal n e
    | none =>
      have wf := h.inventory
      simp only [Context.wellFormed,Bool.and_eq_true] at wf
      have ok := List.all_eq_true.mp wf.1.1.1.1.1.1 _ h.known
      simp only [ordinaryRole,Bool.and_eq_true] at ok
      simpa [legalName,h.dynamicName e] using ok.1.1
  simp only [legalName,Bool.and_eq_true] at clean
  exact ⟨h.inventory,c.assigned ctx,h.known,h.database,h.authorization,
    by rw [c.target]; exact clean.1,by rw [c.target]; simpa using clean.2⟩

/-- Exact characterization for arbitrary well-formed input states.
The occupied branch returns the original entries verbatim, irrespective
of the requested owner's identity. -/
theorem Certificate.exact_effect (c : Certificate cmd) :
    Transition ctx cmd owner created after [] ↔
      Requirements c.plan ctx ∧ owner = c.plan.owner.resolve ctx ∧
      created = c.plan.vacant ctx ∧ after = c.plan.after ctx := by
  constructor
  · intro tr
    have e : Eligible ctx cmd owner := by
      cases tr with
      | created ok | skipped ok => exact ok
    have assigned := e.authorization.symm.trans (c.assigned ctx)
    have eq := Option.some.inj assigned
    subst owner
    have dyn : c.plan.name = none → (c.plan.owner.resolve ctx).startsWith "pg_" = false := by
      intro absent
      simpa [c.target,Plan.target,absent] using e.unreserved
    cases tr with
    | created _ free =>
      rw [c.target] at free
      have v : c.plan.vacant ctx = true := decide_eq_true free
      exact ⟨⟨e.inventory,e.roleExists,e.canCreate,e.canSet,dyn,.inr v⟩,rfl,v.symm,
        by simp [Plan.after,v,c.target]⟩
    | skipped _ guard occupied =>
      rw [c.target] at occupied
      have v : c.plan.vacant ctx = false := by simp [Plan.vacant,occupied]
      exact ⟨⟨e.inventory,e.roleExists,e.canCreate,e.canSet,dyn,.inl (c.guarded.symm.trans guard)⟩,
        rfl,v.symm,by simp [Plan.after,v]⟩
  · rintro ⟨h,rfl,rfl,rfl⟩
    by_cases free : c.plan.target ctx ∉ ctx.namespaces.map NamespaceEntry.name
    · have v : c.plan.vacant ctx = true := decide_eq_true free
      rw [Plan.after,v,ite_eq_left rfl,← c.target]
      exact .created (c.eligible h) (by rw [c.target]; exact free)
    · have v : c.plan.vacant ctx = false := decide_eq_false free
      have guard := h.available.resolve_right (by simp [v])
      rw [Plan.after,v,ite_eq_right (by decide)]
      exact .skipped (c.eligible h) (c.guarded.trans guard)
        (by rw [c.target]; exact Decidable.byContradiction free)

theorem Certificate.possible (c : Certificate cmd) :
    ∃ ctx owner after, Transition ctx cmd owner true after [] := by
  obtain ⟨ctx,h,v⟩ := c.realizable
  exact ⟨ctx,_,_,c.exact_effect.mpr ⟨h,rfl,v.symm,rfl⟩⟩

end SQLean.SchemaCreation
