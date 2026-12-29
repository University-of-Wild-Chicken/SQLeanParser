import SQLean.SchemaCreation.Spec
import SQLean.IndexContract.Lookup
import SQLean.SchemaJson

namespace SQLean.SchemaCreation
open Advanced SchemaContract
open Lean (Json toJson)

private def binding : Option SchemaRole → Option Owner
  | none => some .implicitCurrent
  | some .currentRole => some .currentRole
  | some .currentUser => some .currentUser
  | some .sessionUser => some .sessionUser
  | some (.named n) => some (.named n)
  | some .publicRole => none

def bind (cmd : CreateSchema) : Option Plan := do
  let (name,auth) := match cmd.target with
    | .named n a => (some n,a)
    | .authorization a => (none,some a)
  return ⟨name,← binding auth,cmd.ifNotExists⟩

private theorem bound (h : bind cmd = some p) :
    (∀ ctx, roleOf ctx cmd = some (p.owner.resolve ctx)) ∧
    (∀ ctx, schemaName cmd (p.owner.resolve ctx) = p.target ctx) ∧
    cmd.ifNotExists = p.guarded := by
  obtain ⟨g,t⟩ := cmd
  cases t with
  | authorization a =>
    cases a <;> simp [bind,binding] at h <;> subst p <;> exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  | named n a =>
    cases a with
    | none => simp [bind,binding] at h; subst p; exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    | some a =>
      cases a <;> simp [bind,binding] at h <;> subst p <;> exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

/-- An existence witness, never a default for the caller's session.
For a named role use that role as actor. The actual derivation is
parametric in the entire state, including any different actor. -/
private def actor : Owner → Name
  | .named n => n
  | _ => "a"

private theorem possiblePlan (p : Plan) (ok : ordinaryRole (actor p.owner) = true)
    (dynamic : p.name = none → (actor p.owner).startsWith "pg_" = false) :
    ∃ ctx, Requirements p ctx ∧ p.vacant ctx = true := by
  let a := actor p.owner
  let ctx : Context := ⟨[a],a,a,true,[],[]⟩
  have own : p.owner.resolve ctx = a := by
    unfold ctx a
    cases p.owner <;> rfl
  have wf : ctx.wellFormed = true := by simp [Context.wellFormed,ctx,a,ok]
  have vacant : p.vacant ctx = true := by simp [Plan.vacant,ctx]
  exact ⟨ctx,⟨wf,by rw [own]; exact .head _,rfl,.inl own,
    by rw [own]; exact dynamic,.inr vacant⟩,vacant⟩

def certify? (cmd : CreateSchema) : Option (Certificate cmd) := do
  match h : bind cmd with
  | none => none
  | some p =>
    if ok : ordinaryRole (actor p.owner) then
      if legal : ∀ n ∈ p.name, legalName n = true then
        if dynamic : p.name = none → (actor p.owner).startsWith "pg_" = false then
          let b := bound h
          return ⟨p,b.1,b.2.1,b.2.2,legal,possiblePlan p ok dynamic⟩
        none
      else none
    else none

structure Report (source : String) (cmd : CreateSchema) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  proof : Certificate cmd
  boundPlan : bind cmd = some proof.plan

def check? (source : String) (cmd : CreateSchema) : Option (Report source cmd) := do
  if compact : IndexContract.Lookup.compact source then
    match decoded : decodeCatalogJson source with
    | .ok [] =>
      let c ← certify? cmd
      if h : bind cmd = some c.plan then return ⟨compact,decoded,c,h⟩
      none
    | _ => none
  else none

def profileName := "sqlean-pg16-conditional-schema-v0.1"

private def Owner.json : Owner → Json
  | .named n => Json.mkObj [("name",toJson n)]
  | .implicitCurrent => toJson "IMPLICIT_CURRENT_USER"
  | .currentRole => toJson "CURRENT_ROLE"
  | .currentUser => toJson "CURRENT_USER"
  | .sessionUser => toJson "SESSION_USER"

def Plan.json (p : Plan) : Json :=
  Json.mkObj [("name",toJson p.name),("requestedOwner",p.owner.json),
    ("target",toJson (if p.name.isSome then "written-name" else "requested-owner")),
    ("ifNotExists",toJson p.guarded),("whenVacant",toJson "create-with-requested-owner"),
    ("whenOccupied",toJson (if p.guarded then "preserve-existing-owner" else "excluded"))]

def Plan.conditions (p : Plan) :=
  ["An ordinary PostgreSQL 16.15 session has complete, consistent role and namespace inventories. The requested owner exists. The current user has database CREATE and can become that owner, even for IF NOT EXISTS.",
   if p.name.isSome then "The written schema name is used as given."
   else "The schema takes its name from the requested owner. That name does not start with pg_.",
   if p.guarded then "An occupied target keeps the entire existing namespace and its owner."
   else "The target schema is absent. An empty table inventory does not establish this.",
   "System schema modifications are disabled. Extension scripts, default ACL effects, hooks, concurrent changes and execution are external."]

end SQLean.SchemaCreation
