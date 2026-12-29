import SQLean.CatalogObjectContract.Lookup
import SQLean.RoutinePropertyContract.Projection

/-! Recover routine identities and effective ownership from the pg_proc
portion of a closed ownership inventory. Attribute values stay symbolic. -/
namespace SQLean.RoutinePropertyContract.Owners
open Advanced

private abbrev Owner := ObjectOwnerContract.State
private abbrev Row := ObjectOwnerContract.Object
private abbrev Catalog := AlterObjectContract.State
private abbrev Routine := AlterObjectContract.Object

/-- oid, pg_type key and the spelling used by the identity contract. -/
def arguments : List (Nat × String × String) :=
  [(16,"bool","boolean"), (20,"int8","bigint"), (21,"int2","smallint"), (23,"int4","integer"),
   (25,"text","text"), (1043,"varchar","character varying"), (1700,"numeric","numeric"), (2950,"uuid","uuid")]

def input? (id : Nat) := (arguments.find? (·.1 == id)).map (·.2.2)

def known? (o : Owner) (t : DataType) : Option Nat := do
  let (oid,n,_) ← arguments.find? fun (_,_,arg) => AlterObjectContract.supportedArgument t == some arg
  guard (ObjectOwnerContract.closed o "pg_type" n &&
    o.objects.any (fun r => r.catalog == "pg_type" && r.kind == "b" && r.name == n &&
      r.oid == oid && r.schema == some "pg_catalog"))
  return oid

def visible (o : Owner) (cmd : AlterRoutineProperties) : List Row :=
  let path := (cmd.identity.schema.map (fun n => [n])).getD o.searchPath
  path.flatMap fun ns => o.objects.filter fun r =>
    r.catalog == "pg_proc" && r.name == cmd.identity.name && r.schema == some ns

def label : DroppedRoutineKind → LabelRoutineKind
  | .function => .function
  | .procedure => .procedure
  | .routine => .routine

def independent (k : DroppedRoutineKind) (rows : List Row) (ids : List Nat) :=
  RenameContract.independentFull (label k) (rows.find? (·.args == ids))
    (rows.filter (RenameContract.possibleFull ids))

/-- A nonempty PROCEDURE or ROUTINE signature may match a different
routine after PostgreSQL includes OUT arguments in its second lookup. -/
def supported (o : Owner) (cmd : AlterRoutineProperties) (ts : List DataType) :=
  ts.isEmpty || (ts.length ≤ 100 && o.searchPath.head? == some "pg_catalog" &&
    (ts.mapM (known? o)).any (fun ids =>
      cmd.kind == .function || independent cmd.kind (visible o cmd) ids))

def ready (o : Owner) (cmd : AlterRoutineProperties) : Bool :=
  ObjectOwnerContract.closed o "pg_proc" cmd.identity.name &&
  cmd.identity.schema.all o.usableSchemas.contains &&
  (!ObjectOwnerContract.closed o "pg_database" o.database ||
    o.objects.any (fun r => r.catalog == "pg_database" && r.name == o.database)) &&
  cmd.identity.arguments.all (supported o cmd)

/-- The additional lookup cannot change the input-signature decision,
for any ordering of OUT positions consistent with proargtypes. -/
theorem independent_lookup {rows : List Row} {signatures : List RenameContract.RoutineSignature}
    (fixed : independent k rows ids = true)
    (layout : ∀ o ∈ rows, ∀ sig ∈ signatures, sig.oid = o.oid →
      o.args.Sublist sig.allArgs ∧ (o.kind = "a" → sig.allArgs = o.args)) :
    RenameContract.combineFull (label k) (rows.find? (·.args == ids)) (rows.filter fun o =>
      signatures.any (fun sig => sig.oid == o.oid && sig.allArgs == ids)) =
      .ok (rows.find? (·.args == ids)) :=
  RenameContract.combineFull_independent layout fixed

def kind? : String → Option AlterObjectContract.Kind
  | "f" => some .function
  | "p" => some .procedure
  | _ => none

def translate? (r : Row) : Option Routine := do
  let ns ← r.schema
  let kind ← kind? r.kind
  return ⟨kind,r.oid,ns,r.name,r.owner,none,← r.args.mapM input?⟩

def identities (o : Owner) (cmd : AlterRoutineProperties) (rows : List Routine) : Catalog :=
  let schemas := (o.searchPath ++ cmd.identity.schema.toList).eraseDups
  let roles := o.roles.filter fun r => r.name == o.actor || r.inherited
  let superuser := o.roles.any fun r => r.name == o.actor && r.superuser
  ⟨o.database,o.actor,superuser,roles.map (·.name),schemas,schemas,[],o.searchPath,[],rows,[]⟩

structure Observed (source : String) (cmd : AlterRoutineProperties) where
  owner : Owner
  supplied : CatalogObjectContract.Lookup.typeOwner? source = some owner
  closed : ready owner cmd = true
  rows : List Routine
  translated : (visible owner cmd).mapM translate? = some rows
  consistent : AlterObjectContract.legal (identities owner cmd rows) = true

def Observed.objects (obs : Observed source cmd) := identities obs.owner cmd obs.rows

/-- Fail the whole projection on an unrepresentable competitor. In
particular, never drop its row and resolve an otherwise ambiguous call. -/
def inspect? (source : String) (cmd : AlterRoutineProperties) : Option (Observed source cmd) := do
  let ⟨o,supplied⟩ ← (CatalogObjectContract.Lookup.typeOwner? source).attach
  if closed : ready o cmd then
    let ⟨rows,allRows⟩ ← ((visible o cmd).mapM translate?).attach
    if valid : AlterObjectContract.legal (identities o cmd rows) then
      return ⟨o,supplied,closed,rows,allRows,valid⟩
  none

def ownerKey (r : Row) :=
  (r.oid,r.schema,r.name,r.owner,kind? r.kind,r.args.mapM input?)

def identityKey (t : Routine) :=
  (t.oid,some t.schema,t.name,t.owner,some t.kind,some t.arguments)

private theorem row_identity {r : Row} {t : Routine} (knownRow : translate? r = some t) :
    identityKey t = ownerKey r := by
  simp only [translate?, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at knownRow
  obtain ⟨ns,h,_,kind,_,args,rfl⟩ := knownRow
  simp [identityKey,ownerKey,h,kind,args]

private theorem all_identities {xs : List Row} {ys : List Routine}
    (complete : xs.mapM translate? = some ys) :
    ys.map identityKey = xs.map ownerKey := by
  induction xs generalizing ys with
  | nil => simp at complete; simp [← complete]
  | cons x xs ih =>
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at complete
    obtain ⟨y,one,tail,rest,rfl⟩ := complete
    simp only [List.map_cons,row_identity one,ih rest]

/-- Every overload keeps its address, namespace, owner, kind and ordered signature. -/
theorem Observed.identities_exact (obs : Observed source cmd) :
    obs.objects.objects.map identityKey = (visible obs.owner cmd).map ownerKey :=
  all_identities obs.translated

theorem Observed.ownership (obs : Observed source cmd) (target : Routine) :
    AlterObjectContract.owns obs.objects target = true ↔
    (∃ r ∈ obs.owner.roles, r.name = obs.owner.actor ∧ r.superuser = true) ∨
    (∃ r ∈ obs.owner.roles, (r.name = obs.owner.actor ∨ r.inherited = true) ∧ r.name = target.owner) := by
  simp [AlterObjectContract.owns,Observed.objects,identities,List.any_eq_true,and_assoc]

/-- A nonempty signature accepted for a procedure or routine always
passes the independence test, including on nested inventories. -/
theorem Observed.full_guard (obs : Observed source cmd)
    (kind : cmd.kind ≠ .function) (args : cmd.identity.arguments = some ts) (used : ts ≠ []) :
    ∃ ids, ts.mapM (known? obs.owner) = some ids ∧
      independent cmd.kind (visible obs.owner cmd) ids = true := by
  have h := obs.closed
  have guardKind : (cmd.kind == .function) = false := by
    cases e : cmd.kind <;> first | rfl | exact (kind e).elim
  simp [ready,args,supported,guardKind,used,Option.any_eq_true] at h
  exact h.2.2

/-- Missing, ambiguous, wrong-kind and unowned targets exclude every
completion with the same candidate list and ownership decisions. -/
theorem Observed.excludes (obs : Observed source cmd) {b : Catalog} {s : State}
    (names : routineCandidates b cmd = routineCandidates obs.objects cmd)
    (owns : ∀ t, AlterObjectContract.owns b t = AlterObjectContract.owns obs.objects t)
    (failure : ∀ t, routineCandidates obs.objects cmd = [t] →
      AlterObjectContract.rightKind (.routine cmd.kind cmd.identity) t = true →
      AlterObjectContract.owns obs.objects t = false) :
    ¬ Nonempty (Certificate (some b) (some s) cmd) := by
  rintro ⟨c⟩
  have eq := Option.some.inj c.supplied
  have name := names.symm.trans (eq.symm ▸ c.resolved)
  have owner := (congrArg (fun x => AlterObjectContract.owns x c.target) eq).trans c.owner
  rw [owns,failure _ name c.kind] at owner
  contradiction

theorem transfer {a b : Catalog} {s : State} (actor : a.superuser = b.superuser)
    (step : Property a {s with supports := []} r p out) : Property b s r p out := by
  cases step with
  | volatility ok => exact .volatility ok
  | strict => exact .strict
  | security => exact .security
  | leakproof allowed => exact .leakproof (by rwa [← actor])
  | parallelSafety ok => exact .parallelSafety ok
  | cost exact => exact .cost exact
  | rows set exact => exact .rows set exact
  | config registered installer edit => exact .config registered (by rwa [← actor]) edit
  | support found _ _ =>
    simp only [supportLookup,Bind.bind,Option.bind_eq_some_iff] at found
    obtain ⟨_,_,hit⟩ := found
    obtain ⟨_,_,impossible⟩ := List.exists_of_findSome?_eq_some hit
    contradiction

private theorem transfer_steps {a b : Catalog} {s : State} (actor : a.superuser = b.superuser)
    (steps : Properties a {s with supports := []} r ps out) : Properties b s r ps out := by
  induction steps with
  | nil => exact .nil
  | cons step _ ih => exact .cons (transfer actor step) ih

/-- Every full legal catalog agreeing on the lookup result, namespace
access and effective ownership admits exactly this list of writes.
Unrelated routines, stored configurations and support rows may differ. -/
theorem Observed.complete (obs : Observed source cmd) (p : Projected obs.objects cmd)
    {b : Catalog} {s : State} {r : Attributes}
    (location : AlterObjectContract.locationOK b (.routine cmd.kind cmd.identity) = true)
    (names : routineCandidates b cmd = routineCandidates obs.objects cmd)
    (actor : obs.objects.superuser = b.superuser)
    (owns : AlterObjectContract.owns b p.identity.target = true)
    (input : legal b s = true)
    (entry : s.attributes.find? (·.oid == p.identity.target.oid) = some r) :
    ∃ c : Certificate (some b) (some s) cmd, c.target = p.identity.target ∧
      c.updatedRow = p.plan.writes.foldl Write.apply r := by
  let target : Target b cmd := ⟨p.identity.target,p.identity.signature,location,
    names.trans p.identity.resolved,p.identity.kind,owns⟩
  let plan : Plan b cmd.properties := ⟨p.plan.writes,p.plan.safe,fun t row =>
    transfer_steps actor (p.plan.steps {t with supports := []} row)⟩
  let q : Projected b cmd := ⟨target,p.actions,plan⟩
  exact ⟨q.complete s r input entry,rfl,rfl⟩

def conditions := [
  "Closed PostgreSQL 16.15 pg_proc names, effective search path, schema usage and inherited ownership. Ordinary functions and procedures with stock input type OIDs.",
  "The stored target row is legal. Apply the listed writes in order, preserving omitted fields. A null setting value removes that key. No hooks or concurrent changes."]

end SQLean.RoutinePropertyContract.Owners
