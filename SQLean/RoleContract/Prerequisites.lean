import SQLean.RoleContract.Spec

/-! Partial knowledge of a PostgreSQL role snapshot. Role names are closed
only when supplied by schemaState. Missing role entries carry no negative
information about privileges. The result of a deferred operation never
constructs or changes a catalog. -/
namespace SQLean.RoleContract.Prerequisites
open Advanced

structure Input where
  schema : Option SchemaContract.Context
  catalog : Option Catalog

def Input.coherent (i : Input) : Bool :=
  match i.schema,i.catalog with
  | none,none => true
  | some s,none => s.wellFormed
  | some s,some c => State.wellFormed ⟨s,c⟩
  | none,some _ => false

def Input.role (i : Input) : SchemaRole → Option Name
  | .named n => some n
  | .currentUser | .currentRole => i.schema.map (·.currentUser)
  | .sessionUser => i.schema.map (·.sessionUser)
  | .publicRole => none

def Input.entry (i : Input) (ref : SchemaRole) : Option Entry := do
  let n ← i.role ref
  let c ← i.catalog
  c.entries.find? (·.name == n)

inductive Fact where
  | existsRole (ref : SchemaRole)
  | self (ref : SchemaRole)
  | superuser (ref : SchemaRole)
  | canDrop
  deriving BEq, DecidableEq

def Fact.read (i : Input) : Fact → Option Bool
  | .existsRole (.named n) => i.schema.map (·.roles.contains n)
  | .existsRole .publicRole => some false
  | .existsRole _ => some true
  | .self .currentRole | .self .currentUser => some true
  | .self ref => do return (← i.role ref) == (← i.schema).currentUser
  | .superuser ref => (i.entry ref).map (·.flags.contains .superuser)
  | .canDrop => (i.entry .currentUser).map (fun e =>
      e.flags.contains .superuser || e.flags.contains .createrole)

inductive Requirement where
  | attributes | membership | settings | create | drop | rename
  deriving BEq, DecidableEq

inductive Plan where
  | unchanged
  | reject (state : String)
  | remaining (need : Requirement)
  | branch (fact : Fact) (yes no : Plan)
  deriving BEq, DecidableEq

/-- Specialize known predicates in order. A missing fact stops evaluation
before any later diagnostic. Both continuations remain in the contract. -/
inductive Specializes (i : Input) : Plan → Plan → Prop where
  | unchanged : Specializes i .unchanged .unchanged
  | reject : Specializes i (.reject c) (.reject c)
  | remaining : Specializes i (.remaining n) (.remaining n)
  | yes (known : f.read i = some true) (tail : Specializes i a r) : Specializes i (.branch f a b) r
  | no (known : f.read i = some false) (tail : Specializes i b r) : Specializes i (.branch f a b) r
  | missing (absent : f.read i = none) : Specializes i (.branch f a b) (.branch f a b)

def specialize (i : Input) : (p : Plan) → {r // Specializes i p r}
  | .unchanged => ⟨_,.unchanged⟩
  | .reject _ => ⟨_,.reject⟩
  | .remaining _ => ⟨_,.remaining⟩
  | .branch f a b => match h : f.read i with
    | none => ⟨_,.missing h⟩
    | some true => ⟨_,.yes h (specialize i a).property⟩
    | some false => ⟨_,.no h (specialize i b).property⟩

theorem deterministic {i : Input} {p a b : Plan} (left : Specializes i p a)
    (right : Specializes i p b) : a = b := by
  induction left generalizing b <;> cases right <;> first | rfl | solve_by_elim | grind

def Extends (before after : Input) : Prop :=
  ∀ f v, Fact.read before f = some v → Fact.read after f = some v

theorem transfer {i j : Input} {p r t : Plan} (refines : Extends i j)
    (early : Specializes i p r) (later : Specializes j r t) : Specializes j p t := by
  induction early generalizing t with
  | yes known _ ih => exact .yes (refines _ _ known) (ih later)
  | no known _ ih => exact .no (refines _ _ known) (ih later)
  | _ => exact later

/-- Rechecking a residual under an extending inventory gives the same
answer as supplying that inventory at the start. -/
theorem correspondence {i j : Input} (p : Plan) (refines : Extends i j) :
    (specialize j (specialize i p).val).val = (specialize j p).val :=
  deterministic (transfer refines (specialize i p).property (specialize j _).property)
    (specialize j p).property

theorem empty_refines (i : Input) : Extends ⟨none,none⟩ i := by
  intro f v h
  cases f with
  | existsRole ref | self ref | superuser ref =>
    cases ref <;> simp [Fact.read,Input.entry,Input.role] at h ⊢ <;> exact h
  | canDrop => simp [Fact.read,Input.entry,Input.role] at h

theorem names_refine (s : SchemaContract.Context) (c : Catalog) :
    Extends ⟨some s,none⟩ ⟨some s,some c⟩ := by
  intro f v h
  cases f with
  | existsRole ref | self ref => cases ref <;> exact h
  | superuser ref => cases ref <;> simp [Fact.read,Input.entry,Input.role] at h
  | canDrop => simp [Fact.read,Input.entry,Input.role] at h

def requireRole (r : SchemaRole) (next : Plan) : Plan :=
  .branch (.existsRole r) next (.reject "42704")

/-- No options request a role lookup but change no role attribute.
A nonsuperuser may still not target a distinct superuser. -/
def emptyAlter (r : SchemaRole) : Plan :=
  requireRole r (.branch (.self r) .unchanged
    (.branch (.superuser .currentUser) .unchanged
      (.branch (.superuser r) (.reject "42501") .unchanged)))

/-- For either implicit actor spelling, the early success has the exact
same successor as the full declaration transition on every extension. -/
theorem implicit_alter (s : State) (actor : Entry) (alias : RoleAlias) (ref : SchemaRole)
    (self : ref = .currentRole ∨ ref = .currentUser)
    (present : s.schema.currentUser ∈ s.schema.roles)
    (known : s.lookup s.schema.currentUser = some actor) :
    Specializes ⟨none,none⟩ (emptyAlter ref) .unchanged ∧
    declarationStep s actor alias false ref [] = .ok s := by
  rcases self with rfl | rfl <;> refine ⟨.yes rfl (.yes rfl .unchanged),?_⟩ <;>
    simp [declarationStep,lookupStep,writtenReserved,targetName,present,known]

theorem missing_alter (s : State) (actor : Entry) (alias : RoleAlias) (name : Name)
    (plain : name.startsWith "pg_" = false) (absent : name ∉ s.schema.roles) :
    Specializes ⟨some s.schema,none⟩ (emptyAlter (.named name)) (.reject "42704") ∧
    declarationStep s actor alias false (.named name) [] = .error (.sql "42704") := by
  constructor
  · exact .no (by simp [Fact.read,absent]) .reject
  · simp [declarationStep,lookupStep,writtenReserved,targetName,absent,plain]

private def grant (grantor : Option SchemaRole) (members : List SchemaRole)
    (targets : List MembershipTarget) : Plan :=
  let first := match targets with
    | [] => Plan.remaining .membership
    | t :: _ =>
      if t.columns.isEmpty then requireRole (.named t.name) (.remaining .membership)
      else .reject "0LP01"
  (grantor.toList ++ members).foldr requireRole first

def plan (cmd : RoleDDL) : Plan :=
  match cmd.edit with
  | .create _ flags =>
    if !(flags.map Prod.fst).Nodup then .reject "42601" else .remaining .create
  | .declaration false r [] => if writtenReserved r then .reject "42939" else emptyAlter r
  | .declaration create r options =>
    if !create && writtenReserved r then .reject "42939"
    else match attributeError options with
      | some code => .reject code
      | none => if create then .remaining .create else requireRole r (.remaining .attributes)
  | .alter r flags =>
    if writtenReserved r then .reject "42939"
    else if !(flags.map Prod.fst).Nodup then .reject "42601"
    else if flags.isEmpty then emptyAlter r else requireRole r (.remaining .attributes)
  | .membership m => grant m.grantor [m.member] [⟨m.role,[]⟩]
  | .membershipList m => grant m.grantor m.members m.targets
  | .groupMembers r .. => if writtenReserved r then .reject "42939" else requireRole r (.remaining .membership)
  | .settings c => match c.target with
    | some r => if writtenReserved r then .reject "42939" else requireRole r (.remaining .settings)
    | none => .remaining .settings
  | .dropList (r :: _) _ =>
    let first := match r with
      | .currentRole | .currentUser | .sessionUser => Plan.reject "22023"
      | _ => .remaining .drop
    .branch .canDrop first (.reject "42501")
  | .dropList .. | .drop .. => .branch .canDrop (.remaining .drop) (.reject "42501")
  | .rename .. | .renameSpec .. => .remaining .rename

/-- Names and session identity suffice to certify the no-op, including
SESSION_USER when it still denotes the current role. -/
theorem current_transition (s : State) (actor : Entry) (alias : RoleAlias) (ref : SchemaRole)
    (raw : roleAction ⟨alias,.declaration false ref []⟩ = none)
    (plain : writtenReserved ref = false)
    (same : targetName s ref = some s.schema.currentUser)
    (present : s.schema.currentUser ∈ s.schema.roles)
    (known : s.lookup s.schema.currentUser = some actor) :
    Specializes ⟨some s.schema,none⟩ (plan ⟨alias,.declaration false ref []⟩) .unchanged ∧
    Transition s actor ⟨alias,.declaration false ref []⟩ s := by
  have existsRole : Fact.read ⟨some s.schema,none⟩ (.existsRole ref) = some true := by
    cases ref <;> simp [Fact.read,targetName] at same ⊢
    simp [same,present]
  have isSelf : Fact.read ⟨some s.schema,none⟩ (.self ref) = some true := by
    cases ref <;> simp [Fact.read,targetName,Input.role] at same ⊢ <;> exact same
  constructor
  · simp only [plan,plain,Bool.false_eq_true,↓reduceIte]
    exact .yes existsRole (.yes isSelf .unchanged)
  · refine .declaration raw ?_
    simp [declarationStep,lookupStep,plain,same,present,known]

theorem absent_no_transition (s : State) (actor : Entry) (alias : RoleAlias) (name : Name)
    (plain : name.startsWith "pg_" = false) (absent : name ∉ s.schema.roles) (out : State) :
    ¬ Transition s actor ⟨alias,.declaration false (.named name) []⟩ out := by
  intro derivation
  cases derivation with
  | declaration _ step =>
    rw [(missing_alter s actor alias name plain absent).2] at step
    cases step

theorem attribute_error_no_transition (s : State) (actor : Entry) (alias : RoleAlias)
    (create : Bool) (ref : SchemaRole) (attrs : List RoleAttribute) (code : String)
    (nonempty : attrs ≠ []) (failed : attributeError attrs = some code) (out : State) :
    ¬ Transition s actor ⟨alias,.declaration create ref attrs⟩ out := by
  intro derivation
  cases derivation with
  | declaration _ step =>
    simp [declarationStep,nonempty,failed] at step
    split at step <;> contradiction

theorem reserved_group_no_transition (s : State) (actor : Entry) (name : Name)
    (add : Bool) (members : List SchemaRole) (reserved : name.startsWith "pg_" = true)
    (out : State) :
    ¬ Transition s actor ⟨.group,.groupMembers (.named name) add members⟩ out := by
  intro derivation
  cases derivation with
  | groupMembers allowed _ _ _ => simp [writtenReserved,reserved] at allowed

structure Contract (i : Input) (cmd : RoleDDL) where
  coherent : i.coherent = true
  raw : roleAction cmd = none
  residual : Plan
  judgment : Specializes i (plan cmd) residual

theorem Contract.refines {i j : Input} {cmd : RoleDDL} (a : Contract i cmd)
    (b : Contract j cmd) (h : Extends i j) :
    (specialize j a.residual).val = b.residual :=
  deterministic (transfer h a.judgment (specialize j _).property) b.judgment

def check? (i : Input) (cmd : RoleDDL) : Option (Contract i cmd) :=
  if coherent : i.coherent then
    if raw : roleAction cmd = none then
      let r := specialize i (plan cmd)
      some ⟨coherent,raw,r.val,r.property⟩
    else none
  else none

end SQLean.RoleContract.Prerequisites
