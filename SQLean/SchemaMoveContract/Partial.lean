import SQLean.CatalogObjectContract.Lookup

/-! A source lookup or destination failure does not require the namespace
columns and dependencies of the affected objects. Check those prefixes
against the existing closed ownership, rename and address inventories. -/
namespace SQLean.SchemaMoveContract.Partial
open Advanced CatalogObjectContract.Lookup

private def methodScope (methods : List Name) : SchemaMoveTarget → List Name
  | .catalog (.operatorGroup _ _ m) => if methods.contains m then [m] else []
  | _ => []

private theorem method_scope (methods : List Name) (m : Name) :
    (if methods.contains m then [m] else []).contains m = methods.contains m := by
  cases h : methods.contains m <;> simp

/-- The only access method bit read by resolve concerns the requested
operator group. Forget all location, dependency and extension data. -/
def focus (only : Bool) (target : SchemaMoveTarget) (s : State) : State :=
  {relocationFacts (slice only s.catalog) with accessMethods := methodScope s.accessMethods target}

set_option maxHeartbeats 1200000 in
/-- The owner projection may omit output argument signatures. A lookup
that reaches a missing signature must remain outside the projection. -/
theorem resolve_focus (s : State) (only : Bool) (t : SchemaMoveTarget) :
    RenameContract.Refines (resolve (focus only t s) t) (resolve s t) := by
  cases t with
  | typePath => exact .inr rfl
  | catalog ref =>
    cases ref
    case routine k ns ds os =>
      cases only
      · exact .inr rfl
      cases k
      case function | aggregate => exact .inr rfl
      all_goals
        simp only [resolve]
        iterate 6 apply RenameContract.Refines.prefix; intro
        exact (RenameContract.routineOids_refine s.catalog.inventory _ ns _ _ _).bind
    case writtenRoutine k ns ds os =>
      cases only
      · exact .inr rfl
      simp only [resolve]
      iterate 2 apply RenameContract.Refines.prefix; intro
      exact resolve_routine s.catalog (t := .writtenRoutine k ns ds os) rfl
    case operatorGroup =>
      simp only [resolve,focus,methodScope,method_scope]
      exact .inr rfl
    all_goals exact .inr rfl

theorem destination_focus (s : State) :
    destination (focus only cmd.target s) cmd = destination s cmd := rfl

theorem placement_focus (s : State) :
    placement (focus only cmd.target s) cmd b = placement s cmd b := rfl

def facts (c : CatalogObjectContract.State) : State :=
  let methods := c.inventory.owners.objects.filterMap fun o =>
    if o.catalog == "pg_am" then some o.name else none
  {relocationFacts c with accessMethods := methods}

def supported (only : Bool) (c : CatalogObjectContract.State) : Bool :=
  !only || c.inventory.signatures.isEmpty

theorem resolve_same {s : State} {only : Bool} {t : SchemaMoveTarget} {c : CatalogObjectContract.State}
    (same : focus only t s = focus only t (facts c)) (use : supported only c = true)
    (done : resolve (facts c) t ≠ .error .outside) : resolve s t = resolve (facts c) t := by
  have p := resolve_focus s only t
  rw [same] at p
  have eq : resolve (focus only t (facts c)) t = resolve (facts c) t := by
    cases t with
    | typePath => rfl
    | catalog ref =>
      cases ref
      case routine | writtenRoutine =>
        cases only
        · rfl
        simp [supported] at use
        have e : c = {c with inventory := {c.inventory with signatures := []}} := by rw [← use]
        rw [e]
        rfl
      case operatorGroup => simp only [resolve,focus,methodScope,method_scope]; rfl
      all_goals rfl
  rw [eq] at p
  exact p.settled done

def closedMethod (c : CatalogObjectContract.State) : SchemaMoveTarget → Bool
  | .catalog (.operatorGroup _ _ m) => ObjectOwnerContract.closed c.inventory.owners "pg_am" m
  | _ => true

inductive Decision where
  | refused (source : Bool) (code : String)
  | unchanged (b : CatalogObjectContract.Bound) (o dst : Object)

inductive Judgment (s : State) (cmd : SchemaMove) : Decision → Prop where
  | lookup (failed : resolve s cmd.target = .error (.sql code)) : Judgment s cmd (.refused true code)
  | target (found : resolve s cmd.target = .ok b) (failed : placement s cmd b = .error (.sql code)) :
      Judgment s cmd (.refused false code)
  | same (found : resolve s cmd.target = .ok b) (permitted : destination s cmd = .ok dst)
      (source : addressed s b = .ok o) (matchesName : o.schema = some dst.name)
      (ok : stationary o b.authorized = true) : Judgment s cmd (.unchanged b o dst)

structure Checked (source : String) (cmd : SchemaMove) where
  only : Bool
  catalog : CatalogObjectContract.State
  supplied : moveInput? source = some (only,catalog)
  consistent : CatalogObjectContract.legal catalog = true
  action : actionError cmd = none
  usable : supported only catalog = true
  closed : closedMethod catalog cmd.target = true
  result : Decision
  judgment : Judgment (facts catalog) cmd result

def Checked.Agrees (r : Checked source cmd) (s : State) : Prop :=
  focus r.only cmd.target s = focus r.only cmd.target (facts r.catalog)

theorem addressed_focus (s : State) :
    addressed (focus only t s) b = addressed s b := rfl

theorem Checked.transfer (r : Checked source cmd) (same : r.Agrees s) :
    Judgment s cmd r.result := by
  unfold Agrees at same
  have lookup : resolve s cmd.target = resolve (facts r.catalog) cmd.target := by
    apply Partial.resolve_same same r.usable
    have j := r.judgment
    generalize r.result = d at j
    cases j with
    | lookup bad => rw [bad]; simp
    | target found _ | same found _ _ _ _ => rw [found]; simp
  have dst : destination s cmd = destination (facts r.catalog) cmd := by
    rw [← destination_focus (only := r.only) s, ← destination_focus (only := r.only) (facts r.catalog), same]
  have place : ∀ b, placement s cmd b = placement (facts r.catalog) cmd b := by
    intro b
    rw [← placement_focus (only := r.only) s, ← placement_focus (only := r.only) (facts r.catalog), same]
  have addr : ∀ b, addressed s b = addressed (facts r.catalog) b := by
    intro b
    rw [← addressed_focus (only := r.only) (t := cmd.target) s,
      ← addressed_focus (only := r.only) (t := cmd.target) (facts r.catalog), same]
  generalize result : r.result = d
  have j := r.judgment
  rw [result] at j
  cases j with
  | lookup bad => exact .lookup (lookup.trans bad)
  | target found bad => exact .target (lookup.trans found) ((place _).trans bad)
  | same found valid row name ok =>
    exact .same (lookup.trans found) (dst.trans valid) ((addr _).trans row) name ok

/-- Every completion agreeing on the projected facts fails the same
prerequisite. No namespace dependencies are assumed for a refusal. -/
theorem Checked.excludes (r : Checked source cmd) (same : r.Agrees s)
    (failed : r.result = .refused first code) : ¬ Nonempty (Certificate (some s) cmd) := by
  have proof := r.transfer same
  rw [failed] at proof
  cases proof with
  | lookup bad => exact noSource bad
  | target found bad =>
    apply noMove (e := .sql code) found
    rw [plan,bad]
    rfl

/-- A physical completion must record the namespace of the named row
and agree with its own registered locations. Under these assumptions
every full checker sees the same address and no changes to either list. -/
theorem Checked.certificate (r : Checked source cmd) (same : r.Agrees s)
    (unchanged : r.result = .unchanged b o dst) (valid : legal s = true)
    (coherent : successor s (project s) = s) (position : Located s o dst) :
    ∃ c : Certificate (some s) cmd, c.target = b ∧ c.after = project s ∧ c.moved = [] := by
  have proof := r.transfer same
  rw [unchanged] at proof
  cases proof with
  | same found permitted row _ ok =>
    have idle : project s = relocate s dst.oid [] := by simp [project,relocate]
    exact ⟨⟨s,r.action,rfl,valid,b,found,dst.oid,[],stays row permitted ok position,project s,idle,
      by rw [coherent]; exact valid⟩,rfl,rfl,rfl⟩

def inspect? (source : String) (cmd : SchemaMove) : Option (Checked source cmd) := do
  let ⟨(only,c),input⟩ ← (moveInput? source).attach
  if wf : CatalogObjectContract.legal c then
    if action : actionError cmd = none then
      if use : supported only c then
        if closed : closedMethod c cmd.target then
          match h : resolve (facts c) cmd.target with
          | .error (.sql _) => return ⟨only,c,input,wf,action,use,closed,_,.lookup h⟩
          | .ok b =>
            match d : placement (facts c) cmd b with
            | .error (.sql _) => return ⟨only,c,input,wf,action,use,closed,_,.target h d⟩
            | .ok dst =>
              match row : addressed (facts c) b with
              | .error _ => none
              | .ok o =>
                if eq : o.schema = some dst.name then
                  if ok : stationary o b.authorized then
                    return ⟨only,c,input,wf,action,use,closed,_,.same h (placement_ok d) row eq ok⟩
                none
            | _ => none
          | _ => none
  none

/-- ALTER FUNCTION, PROCEDURE and ROUTINE share the catalog move
operation. The parser keeps written procedure and generic routine modes
in SchemaMoveTarget itself. The positional form here is unmarked and
therefore requires all-argument matching for nonempty signatures. -/
def routine? (cmd : AlterObject) : Option SchemaMove := do
  let .setSchema ns := cmd.action | none
  let .routine kind f := cmd.target | none
  let k : LabelRoutineKind := match kind with
    | .function => .function | .procedure => .procedure | .routine => .routine
  let args := f.arguments.map fun xs => xs.map fun t => RenameArgument.mk none .unspecified t
  return ⟨.catalog (.routine k (f.schema.toList ++ [f.name]) args none),ns⟩

def conditions := [
  "Stable PostgreSQL 16.15 closed catalog names, defined argument types, overloads, search path, schema privileges and access methods.",
  "For a same-schema operation, recorded namespace locations agree with catalog names and include the resolved object."]

end SQLean.SchemaMoveContract.Partial
