import SQLean.RoutinePropertyContract.Owners

/-! ROWS and SUPPORT affect independent fields of pg_proc. Resolve support
functions in the closed owner inventory and ask for the return attributes
only where the selected command reads them. -/
namespace SQLean.RoutinePropertyContract.PlannerFacts
open Advanced SelectContract
open Lean (Json fromJson? toJson)

abbrev Catalog := AlterObjectContract.State
abbrev Owner := ObjectOwnerContract.State

structure Facts where
  returnsSet : List (Nat × Bool)
  returnTypes : List (Nat × Nat)
  deriving Lean.FromJson, Lean.ToJson, BEq, Inhabited

def Facts.valid (facts : Facts) (o : Owner) : Bool :=
  let present := fun id => o.objects.any (fun r =>
    r.catalog == "pg_proc" && r.oid == id && r.kind == "f" && ObjectOwnerContract.closed o "pg_proc" r.name)
  (facts.returnsSet.map Prod.fst).Nodup && (facts.returnTypes.map Prod.fst).Nodup &&
    facts.returnsSet.all (fun p => present p.1) &&
    facts.returnTypes.all (fun (id,ty) => present id && ty > 0 && ty < 4294967296)

def split? (source : String) : Option (String × Facts) := do
  let fields ← ((Json.parse source).bind Json.getObj?).toOption
  let some raw := fields.get? "routinePlannerFacts" | return (source,⟨[],[]⟩)
  let facts : Facts ← (fromJson? raw).toOption
  guard (toJson facts == raw)
  return ((Json.obj (fields.erase "routinePlannerFacts")).compress,facts)

structure Input where
  owner : Owner
  facts : Facts
  target : Nat
  objects : Catalog

def Input.set (i : Input) := i.facts.returnsSet.lookup i.target

/-- The internal argument is supplied by PostgreSQL, so it needs no
type-name lookup. The missing-schema and missing-function cases both
report 42883 for SUPPORT. Ordinary roles still need namespace usage. -/
def Input.support (i : Input) (ref : ConstraintRef) : Option (Option SupportFunction) := do
  guard (ObjectOwnerContract.closed i.owner "pg_proc" ref.name)
  guard (ref.database.all (· == i.owner.database))
  guard (ref.schema.all fun ns => !ns.startsWith "pg_temp" &&
    (i.objects.superuser || i.owner.usableSchemas.contains ns))
  let path := (ref.schema.map fun ns => [ns]).getD i.owner.searchPath
  let some r := path.findSome? (fun ns => i.owner.objects.find? (fun r =>
      r.catalog == "pg_proc" && r.name == ref.name && r.schema == some ns && r.args == [2281])) |
    return none
  guard (r.kind == "f")
  let schema ← r.schema
  guard (r.oid ≥ 16384 || (r.oid < 12000 && schema == "pg_catalog"))
  let ret ← i.facts.returnTypes.lookup r.oid
  return some ⟨r.oid,schema,r.name,ret == 2281,r.oid < 12000⟩

inductive Edit where
  | ordinary (w : Write)
  | rows (n : Estimate)
  | support (f : SupportFunction)

def Edit.apply (r : Attributes) : Edit → Attributes
  | .ordinary w => w.apply r
  | .rows n => {r with rows := n}
  | .support f => {r with support := some f.oid, supportDependency := if f.pinned then none else some f.oid}

theorem Edit.identity (es : List Edit) (r : Attributes) :
    (es.foldl Edit.apply r).oid = r.oid := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    cases e with
    | ordinary w => exact w.oid r
    | _ => rfl

def Edit.report : Edit → Json
  | .ordinary w => w.report
  | .rows n => Json.mkObj [("rows",toJson n)]
  | .support f => Json.mkObj [("support",toJson f.oid),
      ("supportDependency",toJson (if f.pinned then none else some f.oid))]

inductive Step (i : Input) : RoutineProperty → Edit → Prop where
  | ordinary (op : Instruction i.objects p) : Step i p (.ordinary op.write)
  | rows (set : i.set = some true) (num : exactNumber raw = some n) : Step i (.rows raw) (.rows n)
  | support (found : i.support ref = some (some f)) (result : f.returnsInternal = true)
      (access : i.objects.superuser = true) : Step i (.support ref) (.support f)

inductive Plan (i : Input) : List RoutineProperty → List Edit → Prop where
  | nil : Plan i [] []
  | cons (step : Step i p e) (tail : Plan i ps es) : Plan i (p::ps) (e::es)

inductive Refusal (i : Input) : RoutineProperty → Prop where
  | scalar (flag : i.set = some false) : Refusal i (.rows raw)
  | absent (noneFound : i.support ref = some none) : Refusal i (.support ref)
  | wrong (found : i.support ref = some (some f)) (bad : f.returnsInternal = false) :
      Refusal i (.support ref)
  | privilege (denied : i.objects.superuser = false) : Refusal i (.support ref)

private def refused (_ : Refusal i p) (code message : String) : Except Failure {e // Step i p e} :=
  throw (invalid ("postgresql." ++ code) message)

def instruction? (i : Input) : (p : RoutineProperty) → Except Failure {e // Step i p e}
  | .rows raw => do
    let ⟨_,exact⟩ ← estimate raw
    match h : i.set with
    | some true => return ⟨_,.rows h exact⟩
    | some false => refused (.scalar h) "22023" "ROWS requires a set-returning routine"
    | none => throw (unsupported "routine_property.returns_set" "Supply the target's set-returning flag")
  | .support ref => do
    match h : i.support ref with
    | none => throw (unsupported "routine_property.support" "Supply the support lookup and its return type")
    | some none => refused (.absent h) "42883" "No such support function with one internal argument"
    | some (some f) =>
      if ok : f.returnsInternal then
        if access : i.objects.superuser then return ⟨_,.support h ok access⟩
        else
          refused (.privilege (by simpa using access)) "42501" "Specifying a support function requires superuser"
      else
        refused (.wrong h (by simpa using ok)) "42P17" "The support function must return internal"
  | p => do
    let op ← ordinary i.objects p
    return ⟨_,.ordinary op⟩

def edits (i : Input) : (ps : List RoutineProperty) → Except Failure {es // Plan i ps es}
  | [] => return ⟨[],.nil⟩
  | p :: ps => do
    let ⟨_,step⟩ ← instruction? i p
    let ⟨_,tail⟩ ← edits i ps
    return ⟨_,.cons step tail⟩

structure Projected (owner : Owner) (facts : Facts) (objects : Catalog) (cmd : AlterRoutineProperties) where
  identity : Target objects cmd
  actions : Actions identity.target cmd
  writes : List Edit
  steps : Plan ⟨owner,facts,identity.target.oid,objects⟩ cmd.properties writes

def Projected.report (p : Projected owner facts objects cmd) :=
  Json.mkObj [("oid",toJson p.identity.target.oid),("writes",toJson (p.writes.map Edit.report))]

def project (owner : Owner) (facts : Facts) (objects : Catalog) (cmd : AlterRoutineProperties) :
    Except Failure (Projected owner facts objects cmd) := do
  let target ← resolve objects cmd
  let permitted ← actions target.target cmd
  let i : Input := ⟨owner,facts,target.target.oid,objects⟩
  let _ ← edits i (ordered cmd.properties)
  let ⟨writes,steps⟩ ← edits i cmd.properties
  return ⟨target,permitted,writes,steps⟩

structure Completion (i : Input) (b : Catalog) (s : State) : Prop where
  consistent : legal b s = true
  actor : i.objects.superuser = b.superuser
  lookup : ∀ ref hit, i.support ref = some hit → supportLookup b s ref = hit

def agrees (i : Input) (r : Attributes) := ∀ flag, i.set = some flag → r.returnsSet = flag

private theorem same_key {xs : List SupportFunction} {f g : SupportFunction}
    (unique : (xs.map SupportFunction.oid).Nodup) (a : f ∈ xs) (b : g ∈ xs)
    (eq : f.oid = g.oid) : f = g := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp a with rfl | fa <;> rcases List.mem_cons.mp b with rfl | gb
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,gb,eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_,fa,eq⟩))
    · exact ih unique.2 fa gb

private theorem support_valid {b : Catalog} {s : State} {f : SupportFunction}
    (input : legal b s = true) (row : validRow b s r = true)
    (hit : supportLookup b s ref = some f) (kind : f.returnsInternal = true) :
    validRow b s ((Edit.support f).apply r) = true := by
  simp only [supportLookup,Bind.bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,found⟩ := hit
  obtain ⟨_,_,entry⟩ := List.exists_of_findSome?_eq_some found
  have member := List.mem_of_find?_eq_some entry
  have unique : (s.supports.map SupportFunction.oid).Nodup := by
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at input
    exact input.1.1.1.2
  have known : s.supports.any (fun g => g.oid == f.oid && g.returnsInternal) = true :=
    List.any_eq_true.mpr ⟨f,member,by simp [kind]⟩
  have edge : s.supports.any (fun g => g.oid == f.oid && !g.pinned) = !f.pinned := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro present
      obtain ⟨g,mem,h⟩ := List.any_eq_true.mp present
      have key := same_key unique mem member (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
      exact key ▸ (Bool.and_eq_true_iff.mp h).2
    · intro add
      exact List.any_eq_true.mpr ⟨f,member,by simp [add]⟩
  simp only [validRow,Bool.and_eq_true] at row
  simp only [Edit.apply,validRow,Option.all_some,Option.bind_some]
  rw [known,edge]
  simp only [Bool.and_eq_true]
  exact ⟨⟨row.1.1,trivial⟩,by cases f.pinned <;> simp⟩

private theorem unchanged (w : Write) : (w.apply r).returnsSet = r.returnsSet := by
  cases w with
  | config c => cases c <;> rfl
  | _ => rfl

theorem Step.apply {i : Input} {b : Catalog} {s : State}
    (step : Step i p e) (full : Completion i b s)
    (flag : agrees i r) (ok : validRow b s r = true) :
    Property b s r p (e.apply r) ∧ validRow b s (e.apply r) = true ∧
    (e.apply r).returnsSet = r.returnsSet := by
  cases step with
  | ordinary op =>
    exact ⟨Owners.transfer full.actor (op.step _ _),Write.preserves op.safe ok,unchanged op.write⟩
  | rows set num =>
    have known := flag true set
    refine ⟨.rows known num,?_,rfl⟩
    simp [validRow,Edit.apply,known,positive num] at ok ⊢
    grind
  | support found result access =>
    have hit := full.lookup _ _ found
    exact ⟨.support hit (full.actor ▸ access) result,support_valid full.consistent ok hit result,rfl⟩

theorem Plan.apply {i : Input} {b : Catalog} {s : State}
    (steps : Plan i ps es) (full : Completion i b s)
    (flag : agrees i r) (ok : validRow b s r = true) :
    Properties b s r ps (es.foldl Edit.apply r) ∧ validRow b s (es.foldl Edit.apply r) = true := by
  induction steps generalizing r with
  | nil => exact ⟨.nil,ok⟩
  | cons step _ ih =>
    obtain ⟨edit,mid,eq⟩ := step.apply full flag ok
    obtain ⟨rest,after⟩ := ih (fun f h => eq.trans (flag f h)) mid
    exact ⟨.cons edit rest,after⟩

/-- Every completion agreeing on lookup, role and return facts has the
certified update, even if other rows and target attributes differ. -/
theorem Projected.complete (p : Projected owner facts objects cmd)
    {b : Catalog} {s : State} {r : Attributes}
    (location : AlterObjectContract.locationOK b (.routine cmd.kind cmd.identity) = true)
    (names : routineCandidates b cmd = routineCandidates objects cmd)
    (owns : AlterObjectContract.owns b p.identity.target = true)
    (full : Completion ⟨owner,facts,p.identity.target.oid,objects⟩ b s)
    (flag : agrees ⟨owner,facts,p.identity.target.oid,objects⟩ r)
    (entry : s.attributes.find? (·.oid == p.identity.target.oid) = some r) :
    ∃ c : Certificate (some b) (some s) cmd, c.target = p.identity.target ∧
      c.updatedRow = p.writes.foldl Edit.apply r := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp full.consistent).2 r
    (List.mem_of_find?_eq_some entry)
  have proof := p.steps.apply full flag good
  exact ⟨⟨b,rfl,s,rfl,full.consistent,p.identity.target,p.identity.signature,location,
    names.trans p.identity.resolved,p.identity.kind,owns,r,entry,p.actions.nonempty,p.actions.unique,
    p.actions.applicable,_,proof.1,_,rfl,updated_legal full.consistent proof.2⟩,rfl,rfl⟩

private def required (b : Catalog) (s : State) (set : Bool) : RoutineProperty → Prop
  | .rows _ => set = true
  | .support ref => ∃ f, supportLookup b s ref = some f ∧ f.returnsInternal = true ∧ b.superuser = true
  | _ => True

private theorem step_required (proof : Property b s r p out) :
    required b s r.returnsSet p ∧ out.returnsSet = r.returnsSet := by
  cases proof with
  | rows set _ => exact ⟨set,rfl⟩
  | support hit access kind => exact ⟨⟨_,hit,kind,access⟩,rfl⟩
  | config _ _ edit =>
    unfold configResult at edit
    split at edit
    · rename_i change _
      simp only [Option.pure_def,Option.some.injEq] at edit
      subst out
      cases change <;> exact ⟨trivial,rfl⟩
    · split at edit
      · simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at edit
        obtain ⟨_,_,_,_,rfl⟩ := edit
        exact ⟨trivial,rfl⟩
      · contradiction
  | _ => exact ⟨trivial,rfl⟩

private theorem required_all (proof : Properties b s r ps out) (mem : p ∈ ps) :
    required b s r.returnsSet p := by
  induction proof with
  | nil => contradiction
  | cons edit _ ih =>
    have first := step_required edit
    rcases List.mem_cons.mp mem with rfl | later
    · exact first.1
    · rw [← first.2]
      exact ih later

/-- A refused planner property rules out a transition in every completion
at the same resolved target. Other edits cannot repair its prerequisites. -/
theorem Refusal.excludes {i : Input} {b : Catalog} {s : State} (full : Completion i b s)
    (target : Target b cmd) (id : target.target.oid = i.target)
    (flag : ∀ r, s.attributes.find? (·.oid == i.target) = some r → agrees i r)
    (mem : p ∈ cmd.properties) (blocked : Refusal i p) :
    ¬ Nonempty (Certificate (some b) (some s) cmd) := by
  rintro ⟨⟨obj,supplied,st,input,_,row,_,_,resolved,_,_,r,registered,_,_,_,_,proof,_⟩⟩
  cases Option.some.inj supplied
  cases Option.some.inj input
  have same := List.singleton_inj.mp (resolved.symm.trans target.resolved)
  subst row
  have need := required_all proof mem
  have known := flag r (by rw [← id]; exact registered)
  cases blocked with
  | scalar h => exact Bool.noConfusion ((known false h).symm.trans need)
  | absent h =>
    obtain ⟨_,hit,_⟩ := need
    rw [full.lookup _ _ h] at hit
    contradiction
  | wrong h bad =>
    obtain ⟨_,hit,kind,_⟩ := need
    rw [full.lookup _ _ h] at hit
    cases Option.some.inj hit
    exact Bool.noConfusion (kind.symm.trans bad)
  | privilege h =>
    obtain ⟨_,_,_,admin⟩ := need
    exact Bool.noConfusion (h.symm.trans (full.actor.trans admin))

/-- The property AST treats an explicit IN and the default mode alike.
Settle a nonempty PROCEDURE or ROUTINE lookup only if both interpretations
select the same address or report the same SQLSTATE. -/
inductive Outcome where
  | target (oid : Nat)
  | refused (code : String)
  deriving DecidableEq

structure Lookup where
  inventory : RenameContract.State
  kind : LabelRoutineKind
  path : List Name
  ids : List Nat

def Lookup.run (q : Lookup) (allArgs : Bool) : Option Outcome :=
  match RenameContract.resolveRoutineOids q.inventory q.kind q.path q.ids true allArgs with
  | .ok r => some (.target r.oid)
  | .error (.sql code) => some (.refused code)
  | .error .outside => none

def Lookup.certain? (q : Lookup) : Option {d // ∀ mode, q.run mode = some d} := do
  let ⟨d,implicitMode⟩ ← (q.run true).attach
  if same : q.run false = some d then
    return ⟨d,fun mode => by cases mode <;> assumption⟩
  none

theorem Lookup.conflict {q : Lookup} (different : q.run false ≠ q.run true) :
    q.certain? = none := by
  cases h : q.certain? with
  | none => rfl
  | some decision => exact (different ((decision.property false).trans (decision.property true).symm)).elim

private def signatures? (source : String) : Option (List RenameContract.RoutineSignature) := do
  if CatalogObjectContract.Lookup.single source "objectOwners" then return []
  if CatalogObjectContract.Lookup.single source "renameState" then
    let some inv ← (RenameContract.decode source).toOption | none
    return inv.signatures
  let some inv ← (CatalogObjectContract.decode source).toOption | none
  return inv.inventory.signatures

private def exposed? (o : Owner) (t : DataType) : Option Nat := do
  let name ← match t.name with
    | .text => some "text"
    | .uuid => some "uuid"
    | _ => none
  let stock ← Owners.known? o t
  let ty ← (ObjectOwnerContract.closedObject o "pg_type" true [name]).toOption
  guard (ty.oid == stock || (ty.oid ≥ 16384 && ["e","d","r","m","c"].contains ty.kind))
  return ty.oid

/-- When the compact projection could not read a signature, try exact
type OIDs and the nested all-argument rows. A user type shadowing a
stock name can prove a miss even outside the identity serializer. -/
def exact? (source : String) (facts : Facts) (cmd : AlterRoutineProperties) : Option (Except Failure Json) := do
  let args ← cmd.identity.arguments
  guard (!args.isEmpty && args.length ≤ 100)
  let o ← CatalogObjectContract.Lookup.typeOwner? source
  guard (facts.valid o && ObjectOwnerContract.closed o "pg_proc" cmd.identity.name &&
    cmd.identity.schema.all o.usableSchemas.contains &&
    (!ObjectOwnerContract.closed o "pg_database" o.database ||
      o.objects.any (fun r => r.catalog == "pg_database" && r.name == o.database)))
  let catalogFirst := o.searchPath.head? == some "pg_catalog"
  let ids ← args.mapM (if catalogFirst then Owners.known? o else exposed? o)
  let candidates := Owners.visible o cmd
  guard (!catalogFirst || (cmd.kind != .function && !Owners.independent cmd.kind candidates ids))
  let rows ← candidates.mapM Owners.translate?
  let objects := Owners.identities o cmd rows
  guard (AlterObjectContract.legal objects)
  let sigs ← signatures? source
  guard (candidates.all fun r => sigs.all fun s =>
    s.oid != r.oid || decide (r.args.Sublist s.allArgs))
  let q : Lookup := ⟨⟨o,[],[],sigs⟩,Owners.label cmd.kind,
    cmd.identity.schema.toList ++ [cmd.identity.name],ids⟩
  let ⟨answer,_⟩ ← q.certain?
  match answer with
  | .refused code => return .error (invalid ("postgresql." ++ code) "The exact routine lookup failed")
  | .target oid =>
    guard catalogFirst
    let target ← (resolve objects cmd).toOption
    guard (target.target.oid == oid)
    return (project o facts objects cmd).map Projected.report

def inspect? (source : String) (cmd : AlterRoutineProperties) : Option (Except Failure Json) := do
  let (raw,facts) ← split? source
  -- A valid return-fact block remains usable for ordinary edits in the
  -- same snapshot. Names that need all-argument lookup also retain it.
  if raw != source || cmd.properties.any (fun | .rows _ | .support _ => true | _ => false) then
    if let some obs := Owners.inspect? raw cmd then
      guard (facts.valid obs.owner)
      return (project obs.owner facts obs.objects cmd).map Projected.report
  exact? raw facts cmd

def conditions := [
  "Closed PostgreSQL 16.15 routine identities, effective ownership and namespace visibility. Return facts describe the listed pg_proc OIDs. Explicit and default input modes must agree.",
  "The target row is legal. Apply the ordered writes and preserve all omitted fields. A support write includes its normal dependency or null for a pinned function. No hooks or concurrent changes."]

end SQLean.RoutinePropertyContract.PlannerFacts
