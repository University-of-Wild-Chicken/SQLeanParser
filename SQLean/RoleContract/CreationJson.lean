import SQLean.RoleContract.Creation
import Lean.Data.Json

namespace SQLean.RoleContract.Creation
open Advanced
open Lean (Json toJson)

structure Certificate (cmd : RoleDDL) where
  plan : Plan
  bound : cmd = plan.command
  admissible : Admissible plan
  legal : ordinary plan.name = true
  viable : ∃ (s : State) (actor : Entry) (out : State), s.wellFormed = true ∧
    s.lookup s.schema.currentUser = some actor ∧ Transition s actor cmd out

theorem Certificate.exact (c : Certificate cmd) :
    Transition s actor cmd out ↔ effect c.plan s actor = some out := by
  exact (iff_of_eq (congrArg (fun x => Transition s actor x out) c.bound)).trans
    (exact_effect c.admissible)

theorem Certificate.registration_eq (c : Certificate cmd) (step : Transition s actor cmd out) :
    registration out = registration s ++ [(c.plan.name,c.plan.entry.flags,true)] :=
  registers c.admissible (c.bound ▸ step)

structure Exclusion (schema : Option SchemaContract.Context) (cmd : RoleDDL) where
  reason : String
  excludes : ∀ (s : State) (actor : Entry) (out : State), s.wellFormed = true →
    (∀ ctx, schema = some ctx → s.schema = ctx) → ¬ Transition s actor cmd out

inductive Result (schema : Option SchemaContract.Context) (cmd : RoleDDL) where
  | create (unknown : schema = none) (proof : Certificate cmd)
  | impossible (proof : Exclusion schema cmd)

private def creation? (schema : Option SchemaContract.Context) (p : Plan) :
    Option (Result schema p.command) := do
  guard (SchemaContract.ordinaryRole p.name)
  if ok : Admissible p then
    if legal : ordinary p.name = true then
      match h : schema with
      | some ctx =>
        if known : p.name ∈ ctx.roles then
          return .impossible ⟨"duplicate",fun s _ _ _ eq =>
            duplicate ok (by rw [eq ctx h]; exact known)⟩
        else none
      | none =>
        let bootstrap := if p.name = "postgres" then "builder" else "postgres"
        if plain : SchemaContract.ordinaryRole bootstrap = true then
          if distinct : p.name ≠ bootstrap then
            return .create h ⟨p,rfl,ok,legal,possible ok legal bootstrap plain distinct⟩
          else none
        else none
    else
      return .impossible ⟨"reserved",fun _ _ _ _ _ => reserved ok (by simpa using legal)⟩
  else none

def check? (schema : Option SchemaContract.Context) : (cmd : RoleDDL) → Option (Result schema cmd)
  | ⟨a,.create n opts⟩ => creation? schema ⟨a,n,opts⟩
  | ⟨_,.drop n false⟩ => do
    guard (SchemaContract.ordinaryRole n)
    match h : schema with
    | some ctx =>
      if missing : n ∉ ctx.roles then
        return .impossible ⟨"missing",fun _ _ _ wf eq =>
          missing_drop wf (by rw [eq ctx h]; exact missing)⟩
      else none
    | none => none
  | _ => none

def Plan.json (p : Plan) : Json :=
  let flags := p.entry.flags
  let elevated := [RoleFlag.createdb,.replication,.bypassrls].filter flags.contains
  let creator := if flags.contains .superuser then ["SUPERUSER"]
    else "CREATEROLE" :: elevated.map RoleFlag.label
  Json.mkObj [("kind",toJson "create"),("name",toJson p.name),
    ("flags",toJson (flags.map RoleFlag.label)),("passwordFree",toJson true),
    ("connectionLimit",toJson (-1 : Int)),("validUntil",Json.null),
    ("requiresAbsent",toJson true),("creatorFlagsOrSuperuser",toJson creator)]

def externalConditions : List String := [
  "The target name must be absent. The creator must be a superuser or hold all creatorFlagsOrSuperuser.",
  "For a non-superuser creator, supply memberships and createrole_self_grant for the successor. The bootstrap role grants ADMIN without INHERIT or SET. The creator grants any requested INHERIT and SET separately.",
  "The effect is conditional. The current actor and the existing roles are unknown."]

end SQLean.RoleContract.Creation
