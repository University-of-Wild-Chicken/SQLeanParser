import SQLean.RoleContract.Removal
import Lean.Data.Json

namespace SQLean.RoleContract.Removal
open Advanced
open Lean (Json toJson)

structure Certificate (cmd : RoleDDL) where
  plan : Plan
  bound : cmd = plan.command
  ordinaryTarget : ordinary plan.name = true
  viable : ∃ (s : State) (a : Entry) (out : State), s.wellFormed = true ∧
    s.lookup s.schema.currentUser = some a ∧ plan.name ∈ s.schema.roles ∧ Transition s a cmd out
  canFail : ∃ (s : State) (a : Entry), s.wellFormed = true ∧
    s.lookup s.schema.currentUser = some a ∧ ∀ out, ¬ Transition s a cmd out

theorem Certificate.exact (c : Certificate cmd) (wf : s.wellFormed = true)
    (current : s.lookup s.schema.currentUser = some a) :
    (∃ out, Transition s a cmd out) ↔ Requirements c.plan s a :=
  (iff_of_eq (congrArg (fun x => ∃ out, Transition s a x out) c.bound)).trans
    (possible_iff c.ordinaryTarget wf current)

theorem Certificate.stored (c : Certificate cmd) (wf : s.wellFormed = true)
    (current : s.lookup s.schema.currentUser = some a) (step : Transition s a cmd out) :
    image out = if c.plan.name ∈ s.schema.roles then removeStored s c.plan.name else image s :=
  erased (p := c.plan) wf current (c.bound ▸ step)

structure Exclusion (ctx : SchemaContract.Context) (cmd : RoleDDL) where
  reason : String
  excludes : ∀ (s : State) (a : Entry) (out : State), s.wellFormed = true →
    s.lookup s.schema.currentUser = some a → s.schema = ctx → ¬ Transition s a cmd out

private def blocked? (ctx : SchemaContract.Context) (p : Plan) :
    Option (Exclusion ctx p.command) := do
  guard (ordinary p.name)
  if known : p.name ∈ ctx.roles then
    if conflict : p.name = ctx.currentUser ∨ p.name = ctx.sessionUser ∨
        p.name ∈ ctx.namespaces.map (·.owner) then
      let reason := if p.name == ctx.currentUser || p.name == ctx.sessionUser then "active" else "owns-schema"
      return ⟨reason,fun _ _ _ wf current eq => impossible p wf current (eq ▸ known) (eq ▸ conflict)⟩
    else none
  else none

def exclude? (ctx : SchemaContract.Context) : (cmd : RoleDDL) → Option (Exclusion ctx cmd)
  | ⟨alias,.drop n guarded⟩ => blocked? ctx ⟨alias,n,guarded⟩
  | _ => none

private def certify? (p : Plan) : Option (Certificate p.command) := do
  if ok : ordinary p.name = true then
    let login := if p.name == "postgres" then "builder" else "postgres"
    if plain : SchemaContract.ordinaryRole login = true then
      if other : p.name ≠ login then
        have cases := witnesses p ok login plain other
        return ⟨p,rfl,ok,cases.1,cases.2⟩
      else none
    else none
  else none

def check? : (cmd : RoleDDL) → Option (Certificate cmd)
  | ⟨alias,.drop n guarded⟩ => certify? ⟨alias,n,guarded⟩
  | _ => none

def Certificate.json (c : Certificate cmd) : Json :=
  Json.mkObj [("kind",toJson "drop"),("name",toJson c.plan.name),
    ("ifExists",toJson c.plan.ifExists),("requiresAny",toJson ["SUPERUSER","CREATEROLE"]),
    ("whenAbsent",toJson (if c.plan.ifExists then "unchanged" else "excluded")),
    ("whenPresent",Json.mkObj [
      ("requires",toJson ["inactive","notBootstrap","superuserOrAdminOfNonSuperuser",
        "ownsNoSchema","ownsNoDatabase","noOtherDependencies","noRemainingGrantsAsGrantor"]),
      ("remove",toJson ["role","membershipAsRoleOrMember","roleSettings"]),
      ("recompute",toJson ["admin","settableRoles","databaseCreate","dropClear"])])]

def externalConditions : List String := [
  "Conditional DROP effect. The actor must have SUPERUSER or CREATEROLE even for a missing target with IF EXISTS.",
  "A missing role requires IF EXISTS. An existing role must differ from the current, session and bootstrap roles. A non-superuser must have ADMIN on a non-superuser target.",
  "Require clearance of ownership and other shared dependencies. With a membership graph, detach memberships involving the target and check for surviving grants issued by it. Without one, require dropClear including absence of memberships.",
  "No role names, privileges or dependency clearances are inferred from a table list. The order of errors depends on those facts."]

end SQLean.RoleContract.Removal
