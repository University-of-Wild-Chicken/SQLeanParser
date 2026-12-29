import SQLean.RelationLookup
import SQLean.DDLContract.TableStorage

/-! ALTER from an existing rewrite or CREATE TABLE inventory. An exposed
table is a positive observation only. Absence needs an independent, closed
namespace. A rule owner need not be a superuser, or own a child table. -/
namespace SQLean.RelationRuleLookup
open Advanced RelationLookup

def conditions := RelationLookup.conditions ++ [
  "For registered tables, exposeUnqualified identifies the visible pg_class row. A supplied tableNamespace includes the implicit search path and closes all relation names there.",
  "Supplied rule targets give effective ownership and all rewrite rules of the registered relation. Stored simple parents are permanent owned ordinary tables. Inheritance, physical slots and trigger modes remain open."]

structure Hit where
  schema : Name
  name : Name
  kind : String
  owned : Bool
  permanent : Bool
  rules : Option (List RuleContract.Entry)
  deriving Repr, BEq

def selected (h : Hit) (r : RuleContract.Entry) : Bool :=
  r.schema == h.schema && r.relation == h.name

def switches (h : Hit) (rows : List RuleContract.Entry) : List RelationSettingsContract.Switch :=
  (rows.filter (selected h)).map fun r => ⟨r.name,r.enabled,false⟩

def setMode (h : Hit) (n : Name) (m : EventEnable) (rows : List RuleContract.Entry) :=
  rows.map fun r => if selected h r && r.name == n then
    {r with enabled := RelationSettingsContract.mode m} else r

/-- Replacing a rule mode preserves its event, qualification, kind,
relation and all unrelated rules. Restriction to the target commutes
with the full relation-settings patch. -/
theorem rule_patch (h : Hit) (n : Name) (m : EventEnable)
    (rows : List RuleContract.Entry) (r : RelationSettingsContract.Relation)
    (before : r.rules = switches h rows) :
    (Settings.Edit.patch r (.rule n m)).rules = switches h (setMode h n m rows) := by
  simp only [Settings.Edit.patch,before]
  clear before r
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    cases ha : selected h a <;> cases hb : a.name == n <;>
      simp [switches,setMode,ha] at ih ⊢ <;> simp_all [selected]

def Hit.settings (h : Hit) (admin : Bool) : Settings.Target :=
  ⟨h.schema,h.name,h.kind,h.owned,false,admin,h.permanent,[],none,h.rules.map fun rs => (switches h rs).map (·.name)⟩

def Hit.alter (h : Hit) : Alter.Target := ⟨h.kind,h.owned,none⟩

private def userSchema (ns : Name) : Bool :=
  TableNamespace.idOK ns && !ns.startsWith "pg_" && ns != "information_schema"

private def stable (ns : Name) := ns != "pg_temp" && !ns.startsWith "pg_temp_"

def stored (storage : DDLContract.TableStorage.State) (key : Name × Name) : Bool :=
  storage.simpleParents.contains key &&
    storage.stored.any fun row => row.id == key && row.persistence == "p" &&
      row.properties.partition.isNone && row.properties.bound.isNone

private def hit? (rules : Option RuleContract.State) (storage : Option DDLContract.TableStorage.State)
    (schema name : Name) : Option Hit := do
  guard (userSchema schema)
  let permanent := storage.any (stored · (schema,name))
  if let some s := rules then
    let t ← s.targets.find? fun r => r.schema == schema && r.name == name
    guard (!t.systemProtected && ["r","p","f","v","m","S"].contains t.kind &&
      schema ∈ s.usableSchemas && (!permanent || (t.kind == "r" && t.owned && !t.droppedAttributes)))
    return ⟨schema,name,t.kind,t.owned,permanent,some s.rules⟩
  guard permanent
  return ⟨schema,name,"r",true,true,none⟩

def usable (s : RuleContract.State) (tables : Catalog) (db schema : Option Name) : Bool :=
  RuleContract.legal tables s && db.all (· == s.database) && schema.all s.usableSchemas.contains &&
    s.searchPath.contains "pg_catalog" && s.searchPath.all stable &&
    s.rules.all (fun r => s.targets.any (fun t => t.schema == r.schema && t.name == r.relation))

/-- Without a namespace inventory, require a positive identity and explicit
unqualified visibility, or the exact qualified table. Reject a conflicting
earlier relation even when a later rule target is marked visible. -/
def positive? (tables : Catalog) (s : RuleContract.State) (schema : Option Name)
    (n : Name) : Option Name := do
  let path := (schema.map List.singleton).getD s.searchPath
  let ns ← path.find? fun k => tables.any fun t => t.schema == some k && t.name == n
  guard (schema.isSome || (tables.filter fun t => t.name == n && t.exposeUnqualified).map (·.schema) == [some ns])
  return ns

theorem first_visible (found : positive? ts s schema n = some ns) :
    ((schema.map List.singleton).getD s.searchPath).find?
      (fun k => ts.any fun t => t.schema == some k && t.name == n) = some ns := by
  simp only [positive?,Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,first,_,_,eq⟩ := found
  cases eq
  exact first

/-- A miss retains its original namespace certificate. Neither an empty
rule list nor an omitted table is sufficient. -/
inductive Read (src : String) (schema : Option Name) (n : Name) where
  | found (hit : Hit)
  | missing (ns : TableNamespace.State) (registered : DDLContract.SchemaCreate.decode src = .ok (some ns))
      (valid : TableNamespace.wellFormed ns = true) (absent : vacant ns schema n = true)

def Read.hit : Read src schema n → Option Hit
  | .found h => some h
  | .missing .. => none

def read? (src : String) (db schema : Option Name) (n : Name) : Option (Read src schema n) := do
  let obj ← ((← (Lean.Json.parse src).toOption).getObj?).toOption
  guard ((obj.contains "ruleState" || obj.contains "tableNamespace") && obj.contains "tables" &&
    TableNamespace.idOK n && obj.toList.all fun (k,v) =>
      ["ruleState","tableNamespace","tableStorage","tables"].contains k ||
      (k == "rawModeVariables" && v == Lean.Json.arr #[]))
  let ts ← (Advanced.parseCatalogJson src).toOption
  guard (ts.all (·.schema.isSome) && (ts.map (fun t => (t.schema,t.name))).Nodup)
  let rules ← (RuleContract.decode src).toOption
  guard (rules.all (usable · ts db schema) && (rules.isSome || db.isNone))
  let storage ← (DDLContract.TableStorage.decode src).toOption
  match decoded : DDLContract.SchemaCreate.decode src with
  | .error _ => none
  | .ok none =>
    guard storage.isNone
    let k ← positive? ts (← rules) schema n
    return .found (← hit? rules none k n)
  | .ok (some ns) =>
    if valid : TableNamespace.wellFormed ns then
      guard (TableNamespace.compatible ns ts && ns.searchPath.contains "pg_catalog" &&
        ns.searchPath.all stable && schema.all ns.searchPath.contains &&
        rules.all (·.searchPath == ns.searchPath) && storage.all (·.coherent ns ts))
      if miss : vacant ns schema n then return .missing ns decoded valid miss
      let k ← ((schema.map List.singleton).getD ns.searchPath).find? fun k => ns.relations.contains (k,n)
      return .found (← hit? rules storage k n)
    none

def lookup? (src : String) (db schema : Option Name) (n : Name) : Option (Option Hit) :=
  (read? src db schema n).map Read.hit

theorem missing (absent : lookup? src db schema n = some none) :
    ∃ ns, DDLContract.SchemaCreate.decode src = .ok (some ns) ∧
      TableNamespace.wellFormed ns = true ∧ vacant ns schema n = true := by
  obtain ⟨e,_,result⟩ := Option.map_eq_some_iff.mp absent
  cases e with
  | found => contradiction
  | missing ns decoded valid miss => exact ⟨ns,decoded,valid,miss⟩

/-- Any completion whose pg_class keys occur in this inventory must
agree on the failed lookup, even if other matching names exist off path. -/
theorem absent_in_completion {α : Type} (absent : lookup? src db schema n = some none)
    (decoded : DDLContract.SchemaCreate.decode src = .ok (some ns)) (row : Name → Option α)
    (complete : ∀ k ∈ ns.searchPath, ∀ x, row k = some x → (k,n) ∈ ns.relations) :
    ((schema.map List.singleton).getD ns.searchPath).findSome? row = none := by
  obtain ⟨inv,supplied,_,vacancy⟩ := missing absent
  have eq : inv = ns := Option.some.inj (Except.ok.inj (supplied.symm.trans decoded))
  subst inv
  exact no_row ns schema n vacancy row complete

namespace Changes
open RelationSettingsContract Settings

/-- None of the recursive settings, including trigger selection, can
participate in this projection. A nonrecursive derivation works for both
possible values of the administrator bit. -/
theorem admin_steps (admin : Bool) (d : Steps t xs r) (localAction : xs.any recurse = false) :
    Steps {t with superuser := admin} xs r := by
  induction d with
  | empty => exact .empty
  | logged perm _ ih => exact .logged perm (ih (by simpa [recurse] using localAction))
  | oids => exact .oids
  | security => exact .security
  | standard => exact .standard
  | full => exact .full
  | nothing => exact .nothing
  | rules known => exact .rules known
  | user | all | triggers => simp [recurse] at localAction
  | storage plain found => exact .storage plain found
  | compression plain found => exact .compression plain found
  | position => exact .position
  | statistics plain ok found => exact .statistics plain ok found
  | absent plain missing action => exact .absent plain missing action

def project (hit : Option Hit) (su : Bool) := hit.map (·.settings su)

theorem admin_decision (admin : Bool) (d : Decision c (project hit false) r) :
    Decision c (project hit admin) r := by
  cases hit with
  | none => exact d
  | some h =>
    change Decision c (some (h.settings false)) r at d
    change Decision c (some (h.settings admin)) r
    cases d with
    | unauthorized denied => exact .unauthorized denied
    | wrongKind owns kind => exact .wrongKind owns kind
    | wrongAction owns kind actions wrong => exact .wrongAction owns kind actions wrong
    | heap owns kind table safe steps =>
      exact .heap owns kind table safe (admin_steps admin steps (by simpa [localOnly,Hit.settings] using safe))

structure Checked (src : String) (c : AlterRelationSettings) where
  hit : Option Hit
  supplied : lookup? src c.relation.database c.relation.schema c.relation.name = some hit
  ordinal : invalidOrdinal c = false
  result : Result
  decision : Decision c (project hit false) result

theorem Checked.agrees (cert : Checked src c) (ready : visible s c = true)
    (matchesTarget : Agrees s c (project cert.hit s.superuser)) :
    change s c = expected s c (project cert.hit s.superuser) cert.result :=
  Settings.agrees s c cert.ordinal ready matchesTarget (admin_decision s.superuser cert.decision)

private theorem unique_key {rows : List Relation} (x y : Relation)
    (key : (rows.map (fun r => (r.schema,r.name))).Nodup)
    (left : x ∈ rows) (right : y ∈ rows) (schema : x.schema = y.schema) (name : x.name = y.name) :
    x = y := by
  induction rows with
  | nil => contradiction
  | cons head rest ih =>
    simp only [List.map_cons,List.nodup_cons] at key
    simp only [List.mem_cons] at left right
    rcases left with rfl|l <;> rcases right with rfl|r
    · rfl
    · exact (key.1 (List.mem_map.mpr ⟨y,r,Prod.ext schema.symm name.symm⟩)).elim
    · exact (key.1 (List.mem_map.mpr ⟨x,l,Prod.ext schema name⟩)).elim
    · exact ih key.2 l r

/-- On a legal completion even the full settings inventory is unchanged
for an IF EXISTS skip or an inert persistence/OIDS command. -/
theorem Checked.unchanged (cert : Checked src c) (wf : legal s = true) (ready : visible s c = true)
    (same : Agrees s c (project cert.hit s.superuser))
    (inert : cert.result = .skipped ∨ cert.result = .edited .unchanged) :
    change s c = .ok s := by
  rw [cert.agrees ready same]
  rcases inert with h|h
  · rw [h]; rfl
  rw [h]
  have d := admin_decision s.superuser cert.decision
  rw [h] at d
  cases hit : project cert.hit s.superuser with
  | none =>
    rw [hit] at d
    generalize e : Result.edited .unchanged = x at d
    cases d
    split at e <;> contradiction
  | some t =>
    rw [hit] at same
    obtain ⟨r,found,matched,_⟩ := same
    have present : r ∈ s.relations := by
      obtain ⟨_,_,_,_,row,_⟩ := List.findSome?_eq_some_iff.mp found
      exact List.mem_of_find?_eq_some row
    have keys : (s.relations.map (fun r => (r.schema,r.name))).Nodup := by
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at wf
      exact wf.1.2
    simp only [expected,found,Edit.patch,Edit.propagates,Bool.false_eq_true,↓reduceIte]
    have fixed : (s.relations.map fun q =>
        if q.name == t.name && q.schema == t.schema then r else q) = s.relations := by
      conv => rhs; rw [← List.map_id s.relations]
      apply List.map_congr_left
      intro q member
      split
      next eq =>
        simp only [Bool.and_eq_true,beq_iff_eq] at eq
        exact unique_key r q keys present member (matched.schema.trans eq.2.symm) (matched.name.trans eq.1.symm)
      · rfl
    rw [fixed]

theorem Checked.excludes (cert : Checked src c) (ready : visible s c = true)
    (matchesTarget : Agrees s c (project cert.hit s.superuser)) (failure : cert.result = .failed e) :
    ¬ Nonempty (Certificate (some s) c) := by
  have step := cert.agrees ready matchesTarget
  rw [failure] at step
  exact no_certificate_of_failure (why := e) step

def inspect? (src : String) (c : AlterRelationSettings) : Option (Checked src c) := do
  guard (!c.settings.isEmpty)
  if ord : invalidOrdinal c = false then
    let id := c.relation
    let ⟨hit,supplied⟩ ← (lookup? src id.database id.schema id.name).attach
    let choice ← decide? c (project hit false)
    return ⟨hit,supplied,ord,choice.val,choice.property⟩
  none

end Changes

namespace Commands
open RelationAlterContract

def observe? (source : String) (cmd : RelationAlteration) : Option (Option Hit) := do
  let .relation _ _ name _ := cmd.target | none
  guard name.indirection.isEmpty
  if isolated source "relationSettings" then
    let some s ← (RelationSettingsContract.decode source).toOption | none
    guard (RelationSettingsContract.legal s)
    let some r ← Alter.relation? s name | none
    return some ⟨r.schema,r.name,r.kind,r.owned,false,none⟩
  let (db,ns,n) ← match name.path with
    | [n] => some (none,none,n)
    | [ns,n] => some (none,some ns,n)
    | [db,ns,n] => some (some db,some ns,n)
    | _ => none
  if let some o := RelationOwnerLookup.inventory? source then
    let some r ← RelationOwnerLookup.lookup? o db ns n | none
    return some ⟨r.schema,r.name,r.kind,r.owned,false,none⟩
  lookup? source db ns n

/-- A rejected first SET LOGGED needs no information about the second
subcommand, physical rewrite, or table's dependencies. -/
inductive Choice (c : RelationAlteration) : Option Hit → Outcome → Prop where
  | initial (decision : Alter.resolve c (.relation (hit.map Hit.alter)) = some out) :
      Choice c hit out
  | logging (target : c.target = .relation guarded inh name [.logged true,step])
      (kind : RelationSettingsContract.accepts c.kind t.kind = true)
      (owned : t.owned = true) (bad : ["r","p","S"].contains t.kind = false) :
      Choice c (some t) (.rejected "42809")

def choice? (c : RelationAlteration) (hit : Option Hit) : Option {r // Choice c hit r} := do
  if let some ⟨out,first⟩ := (Alter.resolve c (.relation (hit.map Hit.alter))).attach then
    return ⟨out,.initial first⟩
  match found : hit, target : c.target with
  | some t,.relation _ _ _ [.logged true,_] =>
    if ok : RelationSettingsContract.accepts c.kind t.kind ∧ t.owned ∧
        ["r","p","S"].contains t.kind = false then
      return ⟨_,found.symm ▸ Choice.logging target ok.1 ok.2.1 ok.2.2⟩
    none
  | _,_ => none

theorem Choice.agrees (wf : legal s = true) (raw : ConstraintActions.relation c = none)
    (same : Alter.Matches s c (.relation (hit.map Hit.alter))) (choice : Choice c hit result) :
    evaluate s c = Alter.expected s result := by
  cases choice with
  | initial proof =>
    cases target : c.target <;> simp only [Alter.Matches,Alter.resolve,target] at same proof
    exact Alter.at_target s c wf raw target same proof
  | logging target kind owns bad =>
    simp only [Alter.Matches,target,Option.map_some,Alter.Agrees,Hit.alter] at same
    obtain ⟨_,found,eq,owner,_⟩ := same
    simp only [evaluate,raw,wf,target,found,eq,owner,kind,owns,bad,Bind.bind,Except.bind,
      Bool.false_eq_true, ↓reduceIte]
    rfl

structure Checked (src : String) (c : RelationAlteration) where
  hit : Option Hit
  supplied : observe? src c = some hit
  raw : ConstraintActions.relation c = none
  action : Prerequisites.Admissible c
  result : Outcome
  choice : Choice c hit result

theorem Checked.agrees (cert : Checked src c) (wf : legal s = true)
    (same : Alter.Matches s c (.relation (cert.hit.map Hit.alter))) :
    evaluate s c = Alter.expected s cert.result := by
  exact Choice.agrees wf cert.raw same cert.choice

theorem Checked.excludes (cert : Checked src c) (wf : legal s = true)
    (same : Alter.Matches s c (.relation (cert.hit.map Hit.alter))) (failure : cert.result = .rejected code) :
    ¬ ∃ after, Transition s c after := by
  have step := cert.agrees wf same
  rw [failure] at step
  exact noSuccessor (code := code) step

theorem Checked.unchanged (cert : Checked src c) (wf : legal s = true)
    (same : Alter.Matches s c (.relation (cert.hit.map Hit.alter))) (success : cert.result = .skipped) :
    Transition s c s := by
  have step := cert.agrees wf same
  rw [success] at step
  exact ⟨wf,step,wf,cert.action⟩

def inspect? (source : String) (cmd : RelationAlteration) : Option (Checked source cmd) := do
  let ⟨hit,supplied⟩ ← (observe? source cmd).attach
  if raw : ConstraintActions.relation cmd = none then
    let ⟨ok⟩ ← Prerequisites.evidence cmd
    let ⟨result,choice⟩ ← choice? cmd hit
    return ⟨hit,supplied,raw,ok,result,choice⟩
  none
end Commands

/-- Prefer the existing projections and only add fields when an explicit
rewrite inventory proves a rule mode transition. -/
structure SettingsReply where
  hit : Option Settings.Target
  result : Settings.Result
  conditions : List String
  outputRules : Option (List RuleContract.Entry) := none

def settings? (src : String) (c : AlterRelationSettings) : Option SettingsReply := do
  if let some cert := Settings.inspect? src c then
    return ⟨cert.hit,cert.result,RelationLookup.conditions,none⟩
  let cert ← Changes.inspect? src c
  let output := match cert.hit,cert.result with
    | some t,.edited (.rule n m) => t.rules.map (setMode t n m)
    | _,_ => none
  return ⟨Changes.project cert.hit false,cert.result,conditions,output⟩

def alter? (src : String) (c : RelationAlteration) : Option (Outcome × List String) := do
  if let some cert := Alter.inspect? src c then
    return (cert.result,RelationLookup.conditions)
  let cert ← Commands.inspect? src c
  return (cert.result,conditions)

end SQLean.RelationRuleLookup
