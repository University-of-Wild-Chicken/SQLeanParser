import SQLean.ForeignContract.Prerequisites

/-! Conditional CREATE and ALTER SERVER. A guarded creation stops at a
duplicate before wrapper lookup. A version-only change preserves options
and bypasses the validator, including when setting the version to NULL. -/
namespace SQLean.ForeignContract.ServerActions
open Advanced
open Lean (Json toJson)

inductive Operation where
  | insert (guarded : Bool) (wrapper : Name) (kind version : Option String)
  | update (version : Option (Option String))

structure Action where
  server : Name
  operation : Operation
  edits : List ForeignOption

def Action.command (a : Action) : ForeignDDL :=
  match a.operation with
  | .insert g w k v => .serverCreate a.server g k v w a.edits
  | .update v => .serverAlter a.server v a.edits

def Action.legal (a : Action) : Bool :=
  idOK a.server && a.edits.all optionOK && match a.operation with
    | .insert _ w k v => idOK w && k.all clean && v.all clean
    | .update v => v.all (·.all clean)

inductive Patch where
  | skip
  | insert (row : Server)
  | update (row : Server)

def Patch.apply (p : Patch) (s : State) : State :=
  match p with
  | .skip => s
  | .insert row => {s with servers := s.servers ++ [row]}
  | .update row =>
    {s with servers := s.servers.map (fun x => if x.name == row.name then row else x)}

private def updatedOptions (w : Wrapper) (old : Server) (ops : List ForeignOption) :=
  if ops.isEmpty then Except.ok old.options else applyOptions w.validator.isNone old.options ops

def Action.resolve (a : Action) (s : State) : Except Error Patch := do
  match a.operation with
  | .insert g fdw k v =>
    if s.servers.any (·.name == a.server) then
      if g then return .skip else throw .duplicate
    let w ← lookup (s.wrappers.find? (·.name == fdw))
    unless s.superuser || w.usage do throw .permission
    let opts ← applyOptions w.validator.isNone [] a.edits
    return .insert ⟨a.server,s.actor,fdw,k,v,opts,true⟩
  | .update v =>
    let old ← lookup (s.servers.find? (·.name == a.server))
    unless s.superuser || s.actor == old.owner do throw .permission
    let w ← lookup (s.wrappers.find? (·.name == old.wrapper))
    let opts ← updatedOptions w old a.edits
    return .update {old with version := v.getD old.version, options := opts}

/-- Agreement includes lookup, permission and option errors and early
exit on an occupied server. No fresh-name premise is needed. -/
theorem Action.exact (a : Action) (s : State) :
    transition s a.command = (a.resolve s).map (fun p => p.apply s) := by
  rcases a with ⟨n,op,ops⟩
  cases op with
  | insert g fdw k v =>
    cases hs : s.servers.any (·.name == n) <;>
      simp only [transition, command, resolve, hs, Bool.false_eq_true, ↓reduceIte]
    · cases hw : s.wrappers.find? (·.name == fdw) with
      | none => simp only [lookup,Bind.bind,Except.bind]; rfl
      | some w =>
        cases hp : (s.superuser || w.usage) <;>
          cases ho : applyOptions w.validator.isNone [] ops <;>
          simp only [lookup,Bind.bind,Except.bind,hp,ho,Bool.false_eq_true,↓reduceIte] <;> rfl
    · cases g <;> rfl
  | update v =>
    cases hs : s.servers.find? (·.name == n) with
    | none => simp only [transition,command,resolve,hs,lookup,Bind.bind,Except.bind]; rfl
    | some old =>
      have hn : old.name = n := beq_iff_eq.mp (List.find?_some (p := fun x : Server => x.name == n) hs)
      subst n
      simp only [transition,command,resolve,hs,lookup,Bind.bind,Except.bind]
      cases hp : (s.superuser || s.actor == old.owner) <;>
        simp only [Bool.false_eq_true,↓reduceIte] <;> try rfl
      cases hw : s.wrappers.find? (·.name == old.wrapper) with
      | none => rfl
      | some w =>
        cases he : ops.isEmpty <;>
          cases ho : applyOptions w.validator.isNone old.options ops <;>
          simp only [updatedOptions,pure,Except.pure,he,ho,
            Bool.false_eq_true,↓reduceIte] <;> rfl

private def validRow (s : State) (v : Server) :=
  idOK v.name && s.roles.contains v.owner && s.wrappers.any (·.name == v.wrapper) &&
    v.version.all clean && v.kind.all clean && optionsOK v.options

private theorem rows_ok (h : wellFormed s = true) :
    (s.servers.map Server.name).Nodup ∧ s.servers.all (validRow s) = true := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2,h.1.2⟩

/-- Keeping every original server name preserves all existing mapping
references. Names must remain unique, including after insertion. -/
private theorem replace_rows {rows : List Server} (h : wellFormed s = true)
    (unique : (rows.map Server.name).Nodup) (legal : rows.all (validRow s) = true)
    (keep : ∀ n, s.servers.any (·.name == n) = true → rows.any (·.name == n) = true) :
    wellFormed {s with servers := rows} = true := by
  simp only [wellFormed,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨⟨⟨⟨⟨h.1.1.1.1.1,unique⟩,h.1.1.1.2⟩,h.1.1.2⟩,legal⟩,?_⟩
  apply List.all_eq_true.mpr
  intro m hm
  have known := List.all_eq_true.mp h.2 m hm
  simp only [Bool.and_eq_true] at known ⊢
  exact ⟨⟨known.1.1,keep m.server known.1.2⟩,known.2⟩

private theorem insert_ok {row : Server} (h : wellFormed s = true)
    (fresh : s.servers.any (·.name == row.name) = false) (good : validRow s row = true) :
    wellFormed ((Patch.insert row).apply s) = true := by
  obtain ⟨unique,legal⟩ := rows_ok h
  apply replace_rows h
  · simp only [List.map_append,List.map_cons,List.map_nil,List.nodup_append]
    refine ⟨unique,by simp,?_⟩
    intro x hx y hy
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain rfl := List.mem_singleton.mp hy
    intro eq
    have found : s.servers.any (·.name == row.name) = true :=
      List.any_eq_true.mpr ⟨m,hm,beq_iff_eq.mpr eq⟩
    simp [found] at fresh
  · simp [List.all_append,legal,good]
  · intro n known
    simp [List.any_append,known]

private theorem update_ok (h : wellFormed s = true) (good : validRow s row = true) :
    wellFormed ((Patch.update row).apply s) = true := by
  obtain ⟨unique,legal⟩ := rows_ok h
  let patch := fun x : Server => if x.name == row.name then row else x
  have same : ∀ x, (patch x).name = x.name := by
    intro x
    unfold patch
    split <;> simp_all
  apply replace_rows (rows := s.servers.map patch) h
  · rw [List.map_map]
    have eq : Server.name ∘ patch = Server.name := funext same
    rwa [eq]
  · apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    unfold patch
    split
    · exact good
    · exact List.all_eq_true.mp legal y hy
  · intro n found
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp found
    exact List.any_eq_true.mpr ⟨patch x,List.mem_map_of_mem hx,by simpa only [same] using eq⟩

private theorem updated_ok {v : Option (Option String)} (old : Server) (known : validRow s old = true)
    (ver : v.all (fun opt : Option String => opt.all clean) = true)
    (opts : updatedOptions w old ops = .ok out) :
    validRow s {old with version := v.getD old.version, options := out} = true := by
  simp only [validRow,Bool.and_eq_true] at known ⊢
  have updated : optionsOK out = true := by
    unfold updatedOptions at opts
    split at opts
    · obtain rfl := Except.ok.inj opts
      exact known.2
    · exact options_legal opts
  refine ⟨⟨⟨known.1.1.1,?_⟩,known.1.2⟩,updated⟩
  cases v
  · exact known.1.1.2
  · exact ver

theorem Action.preserves (a : Action) (legal : a.legal = true) (h : wellFormed s = true)
    (step : a.resolve s = .ok p) : wellFormed (p.apply s) = true := by
  rcases a with ⟨n,op,ops⟩
  cases op with
  | insert g fdw k v =>
    simp only [Action.legal,Bool.and_eq_true] at legal
    simp only [resolve,lookup,Bind.bind,Except.bind,pure,Except.pure] at step
    repeat' first | contradiction | split at step
    all_goals obtain rfl := Except.ok.inj step
    · exact h
    · apply insert_ok h
      · simp_all
      · have actor : s.roles.contains s.actor = true := by
          simp only [wellFormed,Bool.and_eq_true] at h
          exact h.1.1.1.1.1.1.1.1.2
        have wrapper : s.wrappers.any (·.name == fdw) = true := by
          rw [← List.isSome_find?]
          cases hw : s.wrappers.find? (·.name == fdw) with
          | none => simp only [hw] at *; contradiction
          | some _ => rfl
        simp only [validRow,Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨legal.1.1,actor⟩,wrapper⟩,legal.2.2⟩,legal.2.1.2⟩,options_legal (by assumption)⟩
  | update v =>
    simp only [Action.legal,Bool.and_eq_true] at legal
    cases hs : s.servers.find? (·.name == n) with
    | none => simp only [resolve,hs,lookup,Bind.bind,Except.bind] at step; contradiction
    | some old =>
      have good := List.all_eq_true.mp (rows_ok h).2 old (List.mem_of_find?_eq_some hs)
      simp only [resolve,hs,lookup,Bind.bind,Except.bind,pure,Except.pure] at step
      repeat' first | contradiction | split at step
      all_goals obtain rfl := Except.ok.inj step
      all_goals exact update_ok h (updated_ok old good legal.2 (by assumption))

structure Plan (source : String) (cmd : ForeignDDL) where
  inspection : Inspection source cmd
  feasible : inspection.possible = true
  action : Action
  bound : cmd = action.command
  legal : action.legal = true

def plan? (i : Inspection source cmd) : Option (Plan source cmd) := do
  let a : Action ← match cmd with
    | .serverCreate n g k v w ops => some ⟨n,.insert g w k v,ops⟩
    | .serverAlter n v ops => some ⟨n,.update v,ops⟩
    | _ => none
  if h : i.possible then
    if bound : cmd = a.command then
      if legal : a.legal then return ⟨i,h,a,bound,legal⟩
  none

/-- A successful resolution is equivalent to a certificate with exactly
that successor. Input consistency suffices for the output invariant. -/
theorem Plan.iff_success (p : Plan source cmd) (legal : wellFormed s = true) :
    (∃ c : Certificate (some s) cmd, c.after = out) ↔
    ∃ patch, p.action.resolve s = .ok patch ∧ patch.apply s = out := by
  have eq := (congrArg (transition s) p.bound).trans (p.action.exact s)
  constructor
  · rintro ⟨⟨before,after,supplied,_,step,_⟩,rfl⟩
    obtain rfl := Option.some.inj supplied
    rw [eq] at step
    cases hr : p.action.resolve s with
    | error => simp [hr, Except.map] at step
    | ok patch => exact ⟨patch,rfl,by simpa [hr, Except.map] using step⟩
  · rintro ⟨patch,step,rfl⟩
    have output := p.action.preserves p.legal legal step
    refine ⟨⟨s,_,rfl,legal,?_,output⟩,rfl⟩
    rw [eq,step]
    rfl

def conditions := [
  "Complete PostgreSQL 16.15 foreign catalog with stable roles, effective wrapper USAGE and direct ownership without inherited owner rights. Creation gives the actor server USAGE.",
  "Standalone server DDL outside extension scripts. No event triggers or concurrent changes. An installed validator on the write path requires separate evidence.",
  "Apply edits in order to this server alone. Value indices are zero-based positions in the typed option list."]

def Plan.json (p : Plan source cmd) : Json :=
  let a := p.action
  let details : List (String × Json) := match a.operation with
    | .insert guard w k v =>
      [("operation",toJson "insert"),("missingServer",toJson "insert"),
       ("existingServer",toJson (if guard then "skip" else "42710")),
       ("wrapper",toJson w),("owner",toJson "current-user"),("kind",toJson k),
       ("version",toJson v),("authorizedBy",toJson ["superuser","wrapper-usage"]),
       ("checkValidator",toJson true)]
    | .update v =>
      [("operation",toJson "update"),("missingServer",toJson "42704"),
       ("existingServer",toJson "update"),("replaceVersion",toJson v.isSome),
       ("version",toJson v.join),("authorizedBy",toJson ["superuser","server-owner"]),
       ("checkValidator",toJson (!a.edits.isEmpty))]
  let effect := Json.mkObj (details ++ [("server",toJson a.server),("denied",toJson "42501"),
    ("missingWrapper",toJson "42704"),("edits",toJson (a.edits.zipIdx.map fun (op,i) => editJson op i))])
  let doc := p.inspection.json.setObjVal! "status" (toJson "valid")
  let doc := doc.setObjVal! "conditions" (toJson conditions)
  let doc := doc.setObjVal! "resolution" (toJson "conditional-foreign-server")
  doc.setObjVal! "effect" effect

end SQLean.ForeignContract.ServerActions
