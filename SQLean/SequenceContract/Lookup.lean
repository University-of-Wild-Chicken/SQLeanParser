import SQLean.SequenceContract.Json
import SQLean.DDLContract.TableStorage

/-! Sequence counters and lookup facts can be observed independently. Namespace
absence, an occupied CREATE destination and a table at the ALTER address
require no invented sequence parameters or effective membership graph. -/
namespace SQLean.SequenceContract.Lookup
open Advanced NominalContract
open Lean (Json toJson)

inductive Site where
  | create (id : Identity) (allowed used freeType : Bool)
  | missing
  | table (id : Identity)
  | counter (old : Row)
  deriving Repr, DecidableEq, BEq

inductive Action where
  | skip
  | insert (id : Identity) (params : Parameters) (kind : TablePersistence)
  | update (old : Row) (params : Parameters)
  | refuse (code : String)
  deriving Repr, DecidableEq, BEq

def sound (old : Option Parameters) (opts : List SequenceOption) : Bool :=
  opts.all regularOption && decide (opts.map optionKey).Nodup && (parameters old opts).legal

private def state : OptionIssue → String
  | .duplicate | .standaloneName => "42601"
  | .literal => "22P02"
  | .overflow => "22003"
  | .bounds => "22023"
  | .standaloneLogging => "XX000"

/-- The complete stock-type path distinguishes an unknown AS name from
a known noninteger type. An ambiguous integer alias requires nominal binding. -/
def issue (ns : TableNamespace.State) (old : Option Parameters) (opts : List SequenceOption) :
    Option String := do
  if let some e := scanIssue [] opts then return state e
  match opts.find? (fun o => o matches .asNamed _ | .asInterval _) with
  | some (.asInterval _) => return "22023"
  | some (.asNamed [n]) =>
    guard ((integerAlias? n).isNone && TableNamespace.idOK n)
    return if ns.searchPath.any (fun k => ns.types.contains (k,n)) then "22023" else "42704"
  | none => (parameterIssue old opts).map state
  | _ => none

structure Good (old : Option Parameters) (opts : List SequenceOption) : Prop where
  plain : opts.any hasAlias = false
  accepted : sound old opts = true
  unchanged : ownedOption opts = none

structure Bad (ns : TableNamespace.State) (old : Option Parameters) (opts : List SequenceOption)
    (code : String) : Prop where
  plain : opts.any hasAlias = false
  rejected : sound old opts = false
  sqlstate : issue ns old opts = some code

/-- A guarded create checks CREATE permission before the name collision.
Without the guard the option pass precedes both checks. ALTER resolves
its address and checks that it is a sequence before considering options. -/
inductive Decision (ns : TableNamespace.State) : Site → SequenceDDL → Action → Prop where
  | noCreate (early : guarded = true ∨ Good none opts) :
      Decision ns (.create target false used free) ⟨true,guarded,ref,opts,kind⟩ (.refuse "42501")
  | occupied : Decision ns (.create target true true free) ⟨true,true,ref,opts,kind⟩ .skip
  | duplicate (valid : Good none opts) :
      Decision ns (.create target true true free) ⟨true,false,ref,opts,kind⟩ (.refuse "42P07")
  | badCreate (reached : guarded = false ∨ (allowed = true ∧ used = false))
      (failure : Bad ns none opts code) :
      Decision ns (.create target allowed used free) ⟨true,guarded,ref,opts,kind⟩ (.refuse code)
  | fresh (valid : Good none opts) :
      Decision ns (.create target true false true) ⟨true,guarded,ref,opts,kind⟩
        (.insert target (parameters none opts) kind)
  | missing : Decision ns .missing ⟨false,false,ref,opts,.permanent⟩ (.refuse "42P01")
  | absent (nonempty : opts ≠ []) : Decision ns .missing ⟨false,true,ref,opts,.permanent⟩ .skip
  | wrongKind : Decision ns (.table target) ⟨false,guarded,ref,opts,.permanent⟩ (.refuse "42809")
  | badAlter (failure : Bad ns (some old.params) opts code) :
      Decision ns (.counter old) ⟨false,guarded,ref,opts,.permanent⟩ (.refuse code)
  | edit (nonempty : opts ≠ []) (valid : Good (some old.params) opts) :
      Decision ns (.counter old) ⟨false,guarded,ref,opts,.permanent⟩
        (.update old (parameters (some old.params) opts))

/-- Relate a partial observation to a complete sequence state. Only an
insertion needs the default ACL and the stability of other bindings. -/
def Matches (s : State) (tables : Catalog) (actor : RoleContract.Entry)
    (grants : Option CreationGrants) (cmd : SequenceDDL) : Site → Prop
  | .create id allowed used free =>
    creationLookupClosed s cmd.target cmd.persistence = true ∧
    createNamespace s cmd.target cmd.persistence = some id ∧
    createAllowed s id cmd.persistence = allowed ∧ s.types.relations.contains id = used ∧
    (free = true → allowed = true → used = false →
      (!s.types.enums.any (·.id == id) && !s.types.otherTypes.contains id) = true ∧
      stableNames s tables id cmd.persistence = true ∧ ∃ gs, granteesFor s id grants = some gs)
  | .missing => closed s cmd.target = true ∧ usable s cmd.target = true ∧ findRelation s cmd.target = none
  | .table id => findRelation s cmd.target = some id ∧ ∀ r ∈ s.sequences.entries, r.id ≠ id
  | .counter old =>
    closed s cmd.target = true ∧ usable s cmd.target = true ∧
    findRelation s cmd.target = some old.id ∧ old ∈ s.sequences.entries ∧
    old.identity = false ∧ DatabaseContract.canOwn s.roles actor old.owner = true ∧
    ∀ r ∈ s.sequences.entries, r.id = old.id → r = old

def Realized (s : State) (tables : Catalog) (actor : RoleContract.Entry)
    (grants : Option CreationGrants) (cmd : SequenceDDL) : Action → Prop
  | .skip => TransitionWith grants s tables actor cmd s
  | .insert id params kind => ∃ gs, granteesFor s id grants = some gs ∧
      TransitionWith grants s tables actor cmd (created s ⟨id,actor.name,params,none,false,kind⟩ gs)
  | .update old params => TransitionWith grants s tables actor cmd (changed s {old with params})
  | .refuse _ => ∀ out, ¬ TransitionWith grants s tables actor cmd out

private theorem Bad.excludes (h : Bad ns old opts code) (s : State)
    (regular : (boundOptions s opts).all regularOption = true)
    (unique : ((boundOptions s opts).map optionKey).Nodup)
    (bounds : (parameters old (boundOptions s opts)).legal = true) : False := by
  simp only [boundOptions,h.plain,Bool.false_eq_true,ite_false] at regular unique bounds
  have rejected := h.rejected
  simp [sound,regular,unique,bounds] at rejected

theorem Decision.transfer (d : Decision ns site cmd a)
    (matching : Matches s ts actor grants cmd site) : Realized s ts actor grants cmd a := by
  cases d <;> simp only [Matches,Realized] at matching ⊢
  case noCreate =>
    obtain ⟨_,resolved,denied,_⟩ := matching
    intro out step
    cases step with
    | create _ bound eligible | «exists» _ bound eligible =>
      rw [Option.some.inj (bound.symm.trans resolved),denied] at eligible
      contradiction
  case occupied => exact .exists matching.1 matching.2.1 matching.2.2.1 matching.2.2.2.1
  case duplicate =>
    obtain ⟨_,resolved,_,taken,_⟩ := matching
    intro out step
    cases step with
    | create _ bound _ fresh =>
      rw [Option.some.inj (bound.symm.trans resolved)] at fresh
      contradiction
  case badCreate reached bad =>
    obtain ⟨_,resolved,_,occupied,_⟩ := matching
    intro out step
    cases step with
    | create _ _ _ _ _ _ _ regular unique bounds _ => exact bad.excludes s regular unique bounds
    | «exists» _ bound _ taken =>
      obtain ⟨_,vacant⟩ := reached.resolve_left (by decide)
      rw [Option.some.inj (bound.symm.trans resolved),occupied,vacant] at taken
      contradiction
  case fresh opts target guarded ref kind valid =>
    obtain ⟨complete,resolved,eligible,vacant,details⟩ := matching
    obtain ⟨free,stable,gs,acl⟩ := details trivial trivial trivial
    have good := valid.accepted
    simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at good
    refine ⟨gs,acl,?_⟩
    have base := TransitionWith.create (opts := opts) (cond := guarded) (owned := none) (tables := ts) (actor := actor) complete resolved eligible
      (by simp [vacant]) free acl stable
    simp only [boundOptions,valid.plain,Bool.false_eq_true,ite_false] at base
    exact base good.1.1 good.1.2 good.2 (by rw [valid.unchanged]; exact .preserve)
  case missing =>
    intro out step
    cases step with
    | alter _ _ r => rw [matching.2.2] at r; contradiction
  case absent nonempty => exact .missing matching.1 matching.2.1 matching.2.2 nonempty
  case wrongKind =>
    obtain ⟨resolved,notSequence⟩ := matching
    intro out step
    cases step with
    | missingNamespace _ _ absent | missing _ _ absent => rw [resolved] at absent; contradiction
    | alter _ _ bound member => exact notSequence _ member (Option.some.inj (bound.symm.trans resolved))
  case badAlter bad =>
    obtain ⟨_,_,resolved,_,_,_,uniqueRow⟩ := matching
    intro out step
    cases step with
    | missingNamespace _ _ absent | missing _ _ absent => rw [resolved] at absent; contradiction
    | alter _ _ bound member _ _ _ regular unique bounds _ =>
      rw [uniqueRow _ member (Option.some.inj (bound.symm.trans resolved))] at bounds
      exact bad.excludes s regular unique bounds
  case edit opts old guarded ref nonempty valid =>
    obtain ⟨complete,usage,resolved,member,ordinary,authority,_⟩ := matching
    have good := valid.accepted
    simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at good
    have base := TransitionWith.alter (cond := guarded) (owned := old.ownedBy) (tables := ts) (actor := actor) (grants := grants)
      complete usage resolved member ordinary authority nonempty
    simp only [boundOptions,valid.plain,Bool.false_eq_true,ite_false] at base
    exact base good.1.1 good.1.2 good.2 (by rw [valid.unchanged]; exact .preserve)

private def good? (ns : TableNamespace.State) (old : Option Parameters)
    (opts : List SequenceOption) : Option (PLift (Good old opts)) := do
  if plain : opts.any hasAlias = false then
    if passed : sound old opts = true then
      if stable : ownedOption opts = none then
        guard (issue ns old opts).isNone
        return ⟨⟨plain,passed,stable⟩⟩
  none

private def bad? (ns : TableNamespace.State) (old : Option Parameters)
    (opts : List SequenceOption) : Option {code // Bad ns old opts code} := do
  if plain : opts.any hasAlias = false then
    if failed : sound old opts = false then
      let ⟨code,h⟩ ← (issue ns old opts).attach
      return ⟨code,plain,failed,h⟩
  none

def decide? (ns : TableNamespace.State) : (site : Site) → (cmd : SequenceDDL) →
    Option {a // Decision ns site cmd a}
  | .create _ false _ _, ⟨true,true,_,_,_⟩ => some ⟨_,.noCreate (.inl rfl)⟩
  | .create _ true true _, ⟨true,true,_,_,_⟩ => some ⟨_,.occupied⟩
  | .create id allowed used free, ⟨true,guarded,_,opts,kind⟩ => do
    if let some ⟨code,bad⟩ := bad? ns none opts then
      if h : guarded = false ∨ (allowed = true ∧ used = false) then
        return ⟨_,.badCreate h bad⟩
    let ⟨valid⟩ ← good? ns none opts
    if auth : allowed = false then
      return ⟨.refuse "42501",by rw [auth]; exact .noCreate (.inr valid)⟩
    else
      if taken : used = true then
        if always : guarded = false then
          return ⟨.refuse "42P07",by rw [(show allowed = true by simpa using auth),taken,always]; exact .duplicate valid⟩
      else if fresh : free = true then
        return ⟨.insert id (parameters none opts) kind,by
          rw [(show allowed = true by simpa using auth), Bool.eq_false_iff.mpr taken,fresh]
          exact .fresh valid⟩
    none
  | .missing, ⟨false,false,_,_,.permanent⟩ => some ⟨_,.missing⟩
  | .missing, ⟨false,true,_,opts,.permanent⟩ =>
    if h : opts ≠ [] then some ⟨_,.absent h⟩ else none
  | .table _, ⟨false,_,_,_,.permanent⟩ => some ⟨_,.wrongKind⟩
  | .counter old, ⟨false,_,_,opts,.permanent⟩ => do
    if h : opts ≠ [] then
      if let some ⟨code,bad⟩ := bad? ns (some old.params) opts then
        return ⟨_,.badAlter bad⟩
      let ⟨valid⟩ ← good? ns (some old.params) opts
      return ⟨_,.edit h valid⟩
    none
  | _,_ => none

structure Input where
  ns : TableNamespace.State
  storage : Option DDLContract.TableStorage.State
  inventory : Option Inventory

private def idKey (i : Identity) := (i.schema,i.name)

private def active (ns : TableNamespace.State) (n : Name) : Bool :=
  let suffix := (n.drop 8).toString.toNat?
  suffix.any (fun k => k > 0 && n == "pg_temp_" ++ toString k) &&
    ns.searchPath.filter (·.startsWith "pg_temp_") == [n]

private def coherent (ns : TableNamespace.State) (ts : Catalog) (q : Inventory) : Bool :=
  let names := q.entries.map (·.id) ++ q.tables.map (·.id)
  TableNamespace.idOK q.actor && names.Nodup && q.closedNames.Nodup &&
  q.closedNames.all TableNamespace.idOK && q.closedTypeNames.Nodup &&
  q.closedTypeNames.all TableNamespace.idOK && q.createSchemas.Nodup &&
  q.usageSchemas.Nodup && q.defaultAclSchemas.Nodup &&
  ns.namespaces.all (fun n => ns.createSchemas.contains n == q.createSchemas.contains n) &&
  ns.searchPath.all q.usageSchemas.contains &&
  q.tempNamespace.all (active ns) &&
  names.all (fun i => ns.relations.contains (idKey i)) &&
  q.tables.all (fun t => (tableAt ts t.id).isSome && TableNamespace.idOK t.owner) &&
  q.entries.all fun r => r.params.legal && TableNamespace.idOK r.owner &&
    (tableAt ts r.id).isNone && !r.identity && r.ownedBy.isNone &&
    ((r.persistence == .temporary) == (q.tempNamespace == some r.id.schema))

def input? (src : String) (ts : Catalog) : Option Input := do
  let obj ← ((← (Json.parse src).toOption).getObj?).toOption
  guard (obj.contains "tables" && obj.contains "tableNamespace" &&
    obj.toList.all fun (k,v) => ["tables","tableNamespace","tableStorage","sequenceState"].contains k ||
      (k == "rawModeVariables" && v == .arr #[]))
  let some ns ← (DDLContract.SchemaCreate.decode src).toOption | none
  guard (TableNamespace.wellFormed ns && TableNamespace.compatible ns ts &&
    (ts.map fun t => (t.schema,t.name)).Nodup && ns.searchPath.contains "pg_catalog" &&
    ns.searchPath.contains ns.creationSchema && !ns.searchPath.contains "pg_temp")
  let st ← (DDLContract.TableStorage.decode src).toOption
  let q ← (readState src none).toOption
  guard (!(st.isSome && q.isSome) && st.all (·.coherent ns ts) && q.all (coherent ns ts))
  return ⟨ns,st,q⟩

private def ordinary (n : Name) : Bool := !n.startsWith "pg_" && n != "information_schema"

def Input.temp? (i : Input) : Option (Name × Bool) := do
  if let some s := i.storage then return (← s.tempSchema,s.tempPrivilege)
  let s ← i.inventory
  return (← s.tempNamespace,s.tempPrivilege)

def firstSchema (ns : TableNamespace.State) (ref : SequenceName) : Option Name :=
  let path := (ref.schema.map List.singleton).getD ns.searchPath
  path.find? (fun n => ns.relations.contains (n,ref.name))

private theorem idEq (a b : Identity) : (a == b) = true ↔ a = b := by
  change (a.schema == b.schema && a.name == b.name) = true ↔ a = b
  cases a; cases b; simp

private theorem findIdentity (rs : List Identity) (k : Identity) :
    rs.find? (· == k) = if rs.contains k then some k else none := by
  induction rs with
  | nil => rfl
  | cons head tail ih =>
    by_cases eq : head = k
    · subst head; simp [(idEq k k).mpr rfl]
    · simp [Bool.eq_false_iff.mpr (mt (idEq head k).mp eq),idEq,Ne.symm eq,ih]

/-- Lookup agrees with the full sequence contract whenever the path and
the relations with this spelling agree. A later object cannot override
an earlier match, even when the earlier object is not a sequence. -/
theorem first_match (ns : TableNamespace.State) (s : State) (ref : SequenceName)
    (same : ns.searchPath = s.types.searchPath)
    (present : ∀ n ∈ (ref.schema.map List.singleton).getD ns.searchPath,
      ns.relations.contains (n,ref.name) = s.types.relations.contains ⟨n,ref.name⟩) :
    findRelation s ref = (firstSchema ns ref).map (fun k => ⟨k,ref.name⟩) := by
  unfold findRelation firstSchema
  rw [← same]
  generalize (ref.schema.map List.singleton).getD ns.searchPath = path at *
  induction path with
  | nil => rfl
  | cons head tail ih =>
    rw [List.findSome?_cons,List.find?_cons,findIdentity,present head (by simp)]
    cases h : s.types.relations.contains ⟨head,ref.name⟩
    · exact ih (fun n mem => present n (by simp [mem]))
    · rfl

def Input.site? (i : Input) (cmd : SequenceDDL) : Option Site := do
  let ns := i.ns
  let key := cmd.target
  guard (TableNamespace.idOK key.name)
  if cmd.create then
    let (schema,allowed) ← if cmd.persistence == .temporary then do
        let (tmp,priv) ← i.temp?
        guard (active ns tmp && priv == ns.createSchemas.contains tmp && key.schema.all (fun n => n == tmp || n == "pg_temp"))
        pure (tmp,priv)
      else do
        let dest := key.schema.getD ns.creationSchema
        guard (ordinary dest && ns.searchPath.contains dest)
        pure (dest,ns.createSchemas.contains dest)
    let used := ns.relations.contains (schema,key.name)
    let free := !ns.types.contains (schema,key.name)
    return .create ⟨schema,key.name⟩ allowed used free
  guard (key.schema.all fun n => ordinary n && ns.searchPath.contains n)
  let some first := firstSchema ns key | return .missing
  guard (ordinary first || (active ns first && i.temp?.any (·.1 == first)))
  let target : Identity := ⟨first,key.name⟩
  -- PostgreSQL checks ownership before it rejects the relation kind.
  -- A stored descriptor alone does not establish that permission.
  if i.storage.any (fun st => st.simpleParents.contains (idKey target)) then
    return .table target
  let seq ← i.inventory
  if seq.tables.any (fun t => t.id == target && t.owner == seq.actor) then return .table target
  let old ← seq.entries.find? (·.id == target)
  guard (old.owner == seq.actor)
  return .counter old

def Action.params? : Action → Option (Identity × Parameters × TablePersistence)
  | .insert addr p k => some (addr,p,k)
  | .update old p => some (old.id,p,old.persistence)
  | _ => none

def Action.next (a : Action) (i : Input) : Input :=
  match a with
  | .insert addr p k =>
    {i with
      ns := {i.ns with relations := i.ns.relations ++ [idKey addr]}
      inventory := i.inventory.map fun q =>
        {q with entries := q.entries ++ [⟨addr,q.actor,p,none,false,k⟩]}}
  | .update old p =>
    {i with inventory := i.inventory.map fun q =>
      {q with entries := q.entries.map fun r => if r.id == old.id then {old with params := p} else r}}
  | _ => i

theorem changed_inventory (s : State) (st : Option DDLContract.TableStorage.State)
    (ns : TableNamespace.State) (r : Row) (p : Parameters) :
    ((Action.update r p).next ⟨ns,st,some s.sequences⟩).inventory =
      some (changed s {r with params := p}).sequences := by
  rfl

theorem created_inventory (s : State) (st : Option DDLContract.TableStorage.State)
    (ns : TableNamespace.State) (addr : Identity) (p : Parameters) (k : TablePersistence)
    (gs : List Name) :
    ((Action.insert addr p k).next ⟨ns,st,some s.sequences⟩).inventory =
      some (created s ⟨addr,s.sequences.actor,p,none,false,k⟩ gs).sequences := by
  rfl

def conditions := [
  "PostgreSQL 16.15, ordinary fully defined types, stock pg_catalog and default tablespaces. No recovery, concurrent DDL, extension scripts, event triggers or storage failures.",
  "tableNamespace closes relation and type names on the effective path including implicit schemas, with effective CREATE rights. Supplied storage or sequence metadata describes the same actor and current backend temporary namespace.",
  "Sequence counters include the physical last_value and is_called values. The actor directly owns every changed sequence and every table used for a wrong-kind refusal. ACLs, dependency rows, session-local nextval caches and WAL lie outside this projection."]

structure Checked (src : String) (ts : Catalog) (cmd : SequenceDDL) where
  input : Input
  decoded : input? src ts = some input
  site : Site
  resolved : input.site? cmd = some site
  action : Action
  derived : Decision input.ns site cmd action
  compatible : TableNamespace.compatible (action.next input).ns ts = true

def inspect? (src : String) (ts : Catalog) (cmd : SequenceDDL) :
    Option (Checked src ts cmd) := do
  let ⟨i,supplied⟩ ← (input? src ts).attach
  let ⟨s,h⟩ ← (i.site? cmd).attach
  let ⟨a,d⟩ ← decide? i.ns s cmd
  if let .insert addr _ _ := a then
    guard (i.inventory.all fun q => q.defaultAclSchemas.contains addr.schema)
  if ok : TableNamespace.compatible (a.next i).ns ts = true then
    return ⟨i,supplied,s,h,a,d,ok⟩
  none

def Action.accepted : Action → Bool
  | .refuse _ => false
  | _ => true

theorem Checked.iff_step (c : Checked src ts cmd) (matching : Matches s ts actor grants cmd c.site) :
    (∃ out, TransitionWith grants s ts actor cmd out) ↔ c.action.accepted = true := by
  have valid := c.derived.transfer matching
  cases h : c.action <;> rw [h] at valid
  case skip | update =>
    exact ⟨fun _ => rfl,fun _ => ⟨_,valid⟩⟩
  case insert =>
    obtain ⟨gs,_,step⟩ := valid
    exact ⟨fun _ => rfl,fun _ => ⟨_,step⟩⟩
  case refuse =>
    exact ⟨fun ⟨out,step⟩ => (valid out step).elim,by intro no; contradiction⟩

def Action.unchanged : Action → Bool
  | .skip => true
  | .update old params => old.params == params
  | _ => false

def Checked.catalog (c : Checked src ts cmd) : Json :=
  let doc := (Json.parse src).toOption.getD (Json.mkObj [])
  if c.action.unchanged then doc else
    let next := c.action.next c.input
    let doc := doc.setObjVal! "tableNamespace" (toJson next.ns)
    match next.inventory with
    | some q => updateState doc q
    | none => doc

def Checked.fields (c : Checked src ts cmd) : List (String × Json) :=
  (c.action.next c.input).inventory.toList.map (fun q => ("outputSequenceState",inventoryJson q)) ++
  match c.action.params? with
  | some (addr,p,k) => [("sequenceChange",Json.mkObj [
    ("id",toJson addr),("params",toJson p),("persistence",toJson k)])]
  | none => [("skipped",toJson true)]

end SQLean.SequenceContract.Lookup
