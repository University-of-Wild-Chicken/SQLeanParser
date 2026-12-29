import SQLean.ForeignContract.Prerequisites

/-! Conditional CREATE, ALTER and DROP USER MAPPING.
A successful resolution changes at most the binding for one server and
one role. Guarded absence on DROP is checked before authorization. -/
namespace SQLean.ForeignContract.MappingActions
open Advanced
open Lean (Json toJson)

inductive Operation where
  | insert (guarded : Bool) (edits : List ForeignOption)
  | update (edits : List ForeignOption)
  | remove (guarded : Bool)

structure Action where
  role : SchemaRole
  server : Name
  operation : Operation

def Action.command (a : Action) : ForeignDDL :=
  match a.operation with
  | .insert g ops => .mappingCreate a.role a.server g ops
  | .update ops => .mappingAlter a.role a.server ops
  | .remove g => .mappingDrop a.role a.server g

inductive Patch where
  | skip
  | insert (role : Option Name) (opts : Options)
  | update (role : Option Name) (opts : Options)
  | remove (role : Option Name)

private def matchesKey (n : Name) (r : Option Name) (m : Mapping) :=
  m.server == n && m.role == r

def Patch.apply (p : Patch) (server : Name) (s : State) : State :=
  match p with
  | .skip => s
  | .insert r opts => {s with mappings := s.mappings ++ [⟨r,server,opts⟩]}
  | .update r opts =>
    let updated := s.mappings.map fun m => if matchesKey server r m then {m with options := opts} else m
    {s with mappings := updated}
  | .remove r => {s with mappings := s.mappings.filter fun m => !(matchesKey server r m)}

private def absence : Operation → Except Error Patch
  | .remove true => .ok .skip
  | _ => .error .missing

/-- A write has an initial option list. Its edits resolve in statement
order. A validator may still leave the write outside the modeled state. -/
private def write (s : State) (srv : Server) (old : Options) (ops : List ForeignOption)
    (patch : Options → Patch) : Except Error Patch := do
  let wrapper ← lookup (s.wrappers.find? (·.name == srv.wrapper))
  return patch (← applyOptions wrapper.validator.isNone old ops)

def Action.resolve (a : Action) (s : State) : Except Error Patch :=
  match bindRole s a.role with
  | .error _ => absence a.operation
  | .ok r =>
    match s.servers.find? (·.name == a.server) with
    | none => absence a.operation
    | some srv =>
      let row := s.mappings.find? (fun m => m.server == a.server && m.role == r)
      let access := permitted s srv r
      match a.operation with
      | .insert guard ops =>
        if !access then .error .permission
        else if row.isSome then (if guard then .ok .skip else .error .duplicate)
        else write s srv [] ops (.insert r)
      | .update ops =>
        match row with
        | none => .error .missing
        | some old =>
          if access then write s srv old.options ops (.update r) else .error .permission
      | .remove guard =>
        if !row.isSome then absence (.remove guard)
        else if access then .ok (.remove r) else .error .permission

/-- Before the catalog is supplied the action uses just a role reference,
a server name, and an ordered edit program. Resolving it against a complete
catalog agrees with the foreign DDL semantics even on early exits. -/
theorem Action.exact (a : Action) (s : State) :
    transition s a.command = (a.resolve s).map (fun p => p.apply a.server s) := by
  rcases a with ⟨user,n,op⟩
  cases hu : bindRole s user with
  | error e =>
    have he : e = .missing := by
      cases user <;> simp [bindRole] at hu
      split at hu <;> simp_all
    subst e
    cases op <;> simp only [transition, command, resolve, hu, absence, Bind.bind, Except.bind] <;> try rfl
    next guard => cases guard <;> rfl
  | ok r =>
    cases hs : s.servers.find? (·.name == n) with
    | none =>
      cases op <;> simp only [transition, command, resolve, hu, hs, absence, lookup, Bind.bind, Except.bind, pure, Except.pure] <;> try rfl
      next guard => cases guard <;> rfl
    | some srv =>
      cases op with
      | remove g =>
        cases g <;> cases ha : permitted s srv r <;>
          cases hr : s.mappings.any (fun m => m.server == n && m.role == r) <;>
          simp only [command, transition, resolve, hu, hs, ha, List.isSome_find?, hr, pure, Except.pure,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] <;> rfl
      | insert g ops =>
        cases ha : permitted s srv r <;> cases hr : s.mappings.any (fun m => m.server == n && m.role == r) <;>
          simp only [command, transition, resolve, hu, hs, lookup, Bind.bind, Except.bind, ha, List.isSome_find?,
            hr, pure, Except.pure, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> try rfl
        all_goals try (cases g <;> rfl)
        cases hw : s.wrappers.find? (·.name == srv.wrapper) with
        | none => simp only [write,hw,lookup,Bind.bind,Except.bind]; rfl
        | some w =>
          cases ho : applyOptions w.validator.isNone [] ops <;>
            simp only [write,hw,ho,lookup,Bind.bind,Except.bind] <;> rfl
      | update ops =>
        cases hr : s.mappings.find? (fun m => m.server == n && m.role == r) with
        | none =>
          simp only [command, transition, resolve, hu, hs, lookup, Bind.bind, Except.bind, hr]
          rfl
        | some old =>
          cases ha : permitted s srv r <;>
            simp only [command, transition, resolve, hu, hs, lookup, Bind.bind, Except.bind, ha, pure, Except.pure,
              hr, Bool.false_eq_true, ↓reduceIte] <;> try rfl
          cases hw : s.wrappers.find? (·.name == srv.wrapper) with
          | none => simp only [write,hw,lookup,Bind.bind,Except.bind]; rfl
          | some w =>
            cases ho : applyOptions w.validator.isNone old.options ops <;>
              simp only [write,hw,ho,lookup,Bind.bind,Except.bind] <;> rfl

private def key (m : Mapping) := (m.role,m.server)

private def validRow (s : State) (m : Mapping) :=
  m.role.all s.roles.contains && s.servers.any (·.name == m.server) && optionsOK m.options

private theorem rows_ok (h : wellFormed s = true) :
    (s.mappings.map key).Nodup ∧ s.mappings.all (validRow s) = true := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2,h.2⟩

private theorem replace_rows (h : wellFormed s = true)
    (unique : (rows.map key).Nodup) (legal : rows.all (validRow s) = true) :
    wellFormed {s with mappings := rows} = true := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1,unique⟩,h.1.1.2⟩,h.1.2⟩,legal⟩

private theorem role_exists (h : wellFormed s = true) (hu : bindRole s user = .ok r) :
    r.all s.roles.contains = true := by
  have current : s.roles.contains s.actor = true ∧ s.roles.contains s.sessionUser = true := by
    simp only [wellFormed,Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.2⟩
  cases user <;> simp only [bindRole] at hu
  all_goals try split at hu
  all_goals first | contradiction | obtain rfl := Except.ok.inj hu; simp_all [Option.all]

private theorem insert_ok (h : wellFormed s = true) (hu : bindRole s user = .ok r)
    (hs : s.servers.find? (·.name == n) = some srv)
    (fresh : s.mappings.any (fun m => m.server == n && m.role == r) = false)
    (ho : applyOptions checked [] ops = .ok opts) :
    wellFormed ((Patch.insert r opts).apply n s) = true := by
  obtain ⟨unique,legal⟩ := rows_ok h
  apply replace_rows h
  · simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append]
    refine ⟨unique,by simp,?_⟩
    intro x hx y hy
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain rfl := List.mem_singleton.mp hy
    intro eq
    obtain ⟨hr,hn⟩ := Prod.mk.inj (show (m.role,m.server) = (r,n) from eq)
    have member : s.mappings.any (fun m => m.server == n && m.role == r) = true :=
      List.any_eq_true.mpr ⟨m,hm,by simp [hn,hr]⟩
    simp [member] at fresh
  · have srvMember : s.servers.any (·.name == n) = true :=
      List.any_eq_true.mpr ⟨srv,List.mem_of_find?_eq_some hs,List.find?_some (p := fun x : Server => x.name == n) hs⟩
    rw [List.all_append,legal]
    simp [validRow,role_exists h hu,srvMember,options_legal ho]

private theorem update_ok (h : wellFormed s = true) (ho : applyOptions checked old ops = .ok opts) :
    wellFormed ((Patch.update r opts).apply n s) = true := by
  obtain ⟨unique,legal⟩ := rows_ok h
  apply replace_rows h
  · rw [List.map_map]
    refine (List.map_congr_left (g := key) ?_).symm ▸ unique
    intro m _
    simp only [Function.comp_apply]
    split <;> rfl
  · rw [List.all_map]
    apply List.all_eq_true.mpr
    intro m hm
    have known := List.all_eq_true.mp legal m hm
    simp only [Function.comp_apply]
    split
    · exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp known).1,options_legal ho⟩
    · exact known

private theorem remove_ok (h : wellFormed s = true) :
    wellFormed ((Patch.remove r).apply n s) = true := by
  obtain ⟨unique,legal⟩ := rows_ok h
  apply replace_rows h
  · exact unique.sublist (List.filter_sublist.map key)
  · exact List.all_eq_true.mpr fun m hm => List.all_eq_true.mp legal m (List.mem_filter.mp hm).1

/-- Successful writes preserve all server/role references, mapping
uniqueness and encoding. A client need not assume a legal output. -/
theorem Action.preserves (a : Action) (h : wellFormed s = true)
    (step : a.resolve s = .ok p) : wellFormed (p.apply a.server s) = true := by
  rcases a with ⟨u,n,op⟩
  simp only [resolve,write,lookup,Bind.bind,Except.bind,pure,Except.pure,List.isSome_find?] at step
  cases op <;> simp only [absence] at step
  all_goals repeat' first | contradiction | split at step
  all_goals obtain rfl := Except.ok.inj step
  all_goals first
    | exact h
    | exact remove_ok h
    | exact update_ok h (by assumption)
    | exact insert_ok h (by assumption) (by assumption) (by simp_all) (by assumption)

private def roleOK : SchemaRole → Bool
  | .named n => idOK n && n != "public"
  | _ => true

def Action.edits (a : Action) :=
  match a.operation with
  | .insert _ ops | .update ops => ops
  | .remove .. => []

structure Plan (source : String) (cmd : ForeignDDL) where
  inspection : Inspection source cmd
  feasible : inspection.possible = true
  action : Action
  bound : cmd = action.command
  names : (idOK action.server && roleOK action.role && action.edits.all optionOK) = true

def plan? (i : Inspection source cmd) : Option (Plan source cmd) := do
  let a : Action ← match cmd with
    | .mappingCreate r n g ops => some ⟨r,n,.insert g ops⟩
    | .mappingAlter r n ops => some ⟨r,n,.update ops⟩
    | .mappingDrop r n g => some ⟨r,n,.remove g⟩
    | _ => none
  if h : i.possible then
    if bound : cmd = a.command then
      if legal : idOK a.server && roleOK a.role && a.edits.all optionOK then
        return ⟨i,h,a,bound,legal⟩
  none

theorem Plan.iff_success (p : Plan source cmd) (legal : wellFormed s = true) :
    (∃ c : Certificate (some s) cmd, c.after = out) ↔
    ∃ patch, p.action.resolve s = .ok patch ∧ patch.apply p.action.server s = out := by
  have eq : transition s cmd = (p.action.resolve s).map (fun t => t.apply p.action.server s) :=
    (congrArg (transition s) p.bound).trans (p.action.exact s)
  constructor
  · rintro ⟨⟨before,after,supplied,_,step,_⟩,rfl⟩
    obtain rfl := Option.some.inj supplied
    rw [eq] at step
    cases h : p.action.resolve s with
    | error => simp [h, Except.map] at step
    | ok patch => exact ⟨patch,rfl,by simpa [h, Except.map] using step⟩
  · rintro ⟨patch,step,rfl⟩
    have output := p.action.preserves legal step
    refine ⟨⟨s,_,rfl,legal,?_,output⟩,rfl⟩
    rw [eq,step]
    rfl

def conditions := [
  "Complete PostgreSQL 16.15 foreign catalog with stable roles and effective USAGE. Authorization requires superuser, direct server ownership or a mapping for the actor with USAGE. No inherited owner privileges.",
  "Standalone user mapping DDL. No event triggers, extension scripts, concurrent changes or validator execution. A validator on the write path requires a separate contract.",
  "Apply ordered edits to the selected mapping only. Value indices are zero-based positions in the typed option list."]

private def roleJson : SchemaRole → Json
  | .currentRole | .currentUser => toJson "CURRENT_USER"
  | .sessionUser => toJson "SESSION_USER"
  | .publicRole => toJson "PUBLIC"
  | .named n => Json.mkObj [("name",toJson n)]

def Plan.json (p : Plan source cmd) : Json :=
  let a := p.action
  let (mode,missing,occupied,permissionFirst) := match a.operation with
    | .insert g _ => ("insert","42704",if g then "skip" else "42710",true)
    | .update _ => ("update","42704","update",false)
    | .remove g => ("remove",if g then "skip" else "42704","remove",false)
  let effect := Json.mkObj [("operation",toJson mode),("role",roleJson a.role),
    ("server",toJson a.server),("missingRoleOrServer",toJson missing),
    ("authorizedBy",toJson ["superuser","server-owner","self-with-usage"]),
    ("permissionBeforeMapping",toJson permissionFirst), ("denied",toJson "42501"),
    ("missingMapping",toJson (if permissionFirst then "insert" else missing)),
    ("existingMapping",toJson occupied), ("edits",toJson (a.edits.zipIdx.map fun (op,i) => editJson op i))]
  let doc := p.inspection.json.setObjVal! "status" (toJson "valid")
  let doc := doc.setObjVal! "conditions" (toJson conditions)
  let doc := doc.setObjVal! "resolution" (toJson "conditional-user-mapping")
  doc.setObjVal! "effect" effect

end SQLean.ForeignContract.MappingActions
