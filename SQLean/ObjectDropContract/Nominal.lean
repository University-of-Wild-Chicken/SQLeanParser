import SQLean.ObjectDropContract.Spec
import SQLean.NominalContract.Spec

/-! DROP TYPE and DROP DOMAIN through a supplied type inventory.
Only simple, explicitly written names are eligible. All names in the
command must be absent from every possible binding schema. -/
namespace SQLean.ObjectDropContract.Nominal
open Advanced
open RoutineDropContract (Address)
open NominalContract (Snapshot Identity EnumType)

abbrev Ref := Option Name × Name

def simple (r : Ref) : ObjectTypeName :=
  ⟨⟨.named r.1 r.2,[]⟩,false,false,[]⟩

def path (r : Ref) := r.1.toList ++ [r.2]

/-- Reduction of the existing DROP lookup on this syntax. The equality
below relates this ordered list of probes to the original checker. -/
private def probe (s : State) (domain : Bool) (r : Ref) : Result Address :=
  let hit : Result Object := do
    closedPath s "pg_type" (path r)
    let o ← RoutineDropContract.namedType s.graph (simple r) [] []
    need (!domain || o.kind == "d") "42809"
    return o
  hit >>= fun o => do
    need (RoutineDropContract.mayDrop s.graph o) "42501"
    return RoutineDropContract.objAddr o

def command (domain g c : Bool) (rs : List Ref) : ObjectRemoval :=
  ⟨.types domain (rs.map fun r => .named (simple r)),g,c⟩

private theorem hits (s : State) (rs : List Ref) :
    targetLookups s (command d g c rs) = rs.map (probe s d) := by
  simp only [targetLookups,command,List.map_map]
  rfl

/-- The type inventory lookup fails before domain kind, ownership and
dependency checks. Even a privileged actor cannot supply the missing root. -/
private theorem failed {s : State}
    (known : RoutineDropContract.checkPath s.graph (path r) = .ok ())
    (closed : RenameContract.covered s.graph.names "pg_type" r.2 = true)
    (miss : ObjectOwnerContract.lookup s.graph.names.owners "pg_type" true (path r) (fun _ => true) = none) :
    RoutineDropContract.namedType s.graph (simple r) [] [] = .error (.sql "42704") := by
  simp only [RoutineDropContract.namedType,simple,ObjectTypeName.lookupType,Bool.false_or,List.isEmpty_nil,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,TypeName.scalarBase,ConversionContract.typeName,List.nil_append,
    Bind.bind,Except.bind,pure,Except.pure]
  unfold path at known miss
  conv => lhs; whnf
  simp only [known,closed,miss]
  rfl

def scopes (s : Snapshot) (r : Ref) :=
  (r.1.map List.singleton).getD s.searchPath

def names (s : Snapshot) := s.enums.map EnumType.id ++ s.otherTypes ++ s.relations

/-- A closed inventory overapproximates possible names. Conservatively keep
every supplied relation and table name, and every generated array spelling.
A qualified type requires an accessible namespace on the effective path. -/
def absent (s : Snapshot) (stock : List Name) (ts : Catalog) (r : Ref) : Bool :=
  NominalContract.nameOK r.2 && !r.2.startsWith "_" &&
  !stock.contains r.2 && !(ts.map (·.name)).contains r.2 &&
  (scopes s r).all fun k =>
    s.searchPath.contains k && s.closedNamespaces.contains k &&
    k != "pg_temp" && !k.startsWith "pg_temp_" && !k.startsWith "pg_toast_temp_" &&
    !(names s).any (fun i => i.schema == k && i.name == r.2)

/-- An extension agrees on the effective type path, covers names of types
in closed namespaces, and can answer the catalog probes for these names.
Objects in open schemas and all dependency edges remain unconstrained. -/
structure Covers (s : Snapshot) (stock : List Name) (ts : Catalog) (rs : List Ref)
    (st : State) : Prop where
  search : st.graph.names.owners.searchPath = s.searchPath
  present : ∀ k ∈ s.searchPath, st.graph.names.owners.usableSchemas.contains k = true ∧
    st.graph.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == k) = true
  listed : ∀ o ∈ st.graph.names.owners.objects, o.catalog = "pg_type" →
    ∀ k ∈ s.closedNamespaces, o.schema = some k →
      o.name ∈ stock ∨ o.name ∈ ts.map (·.name) ∨ (⟨k,o.name⟩ : Identity) ∈ names s
  closed : ∀ r ∈ rs, ("pg_type",r.2) ∈ st.closedNames ∧
    RenameContract.covered st.graph.names "pg_type" r.2 = true
  qualified : ∀ k n, (some k,n) ∈ rs → ("pg_namespace",k) ∈ st.closedNames ∧
    RenameContract.covered st.graph.names "pg_namespace" k = true

private theorem missed (facts : Covers s stock ts rs st)
    (gap : absent s stock ts r = true) :
    ObjectOwnerContract.lookup st.graph.names.owners "pg_type" true (path r) (fun _ => true) = none := by
  let owners := st.graph.names.owners
  let candidates := fun scope => owners.objects.filter fun o =>
    o.catalog == "pg_type" && o.schema == scope && o.name == r.2 && true
  simp only [absent,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at gap
  have no : ((scopes s r).map some |>.map candidates).find? (!·.isEmpty) = none := by
    apply List.find?_eq_none.mpr
    intro rows member
    obtain ⟨scope,hs,rfl⟩ := List.mem_map.mp member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    obtain ⟨⟨⟨⟨⟨_,closed⟩,_⟩,_⟩,_⟩,free⟩ := gap.2 k hk
    have empty : candidates (some k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro o ho hit
      simp only [Bool.and_eq_true,beq_iff_eq] at hit
      have listed := facts.listed o ho hit.1.1.1 k (List.contains_iff_mem.mp closed) hit.1.1.2
      rw [hit.1.2] at listed
      rcases listed with h | h | h
      · exact (Bool.eq_false_iff.mp gap.1.1.2) (List.contains_iff_mem.mpr h)
      · exact (Bool.eq_false_iff.mp gap.1.2) (List.contains_iff_mem.mpr h)
      · exact (List.any_eq_false.mp free _ h) (by simp)
    simp [empty]
  change ObjectOwnerContract.lookup owners _ _ _ _ = none
  rcases r with ⟨_|k,n⟩
  · have eq : owners.searchPath = s.searchPath := facts.search
    simp only [scopes,Option.map_none,Option.getD_none,← eq] at no
    simp only [ObjectOwnerContract.lookup,path,Option.toList_none,List.nil_append,↓reduceIte,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    rw [no]
    rfl
  · have seen := (gap.2 k (List.mem_singleton_self _)).1.1.1.1.1
    have ok : owners.usableSchemas.contains k = true := (facts.present _ (List.contains_iff_mem.mp seen)).1
    change ([some k].map candidates).find? (!·.isEmpty) = none at no
    simp only [ObjectOwnerContract.lookup,path,Option.toList_some,List.cons_append,List.nil_append,
        Bool.true_and,ok,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    rw [no]
    rfl

private theorem qualifiedCheck (g : RoutineDropContract.State) (k n : Name) :
    RoutineDropContract.checkPath g [k,n] = (do
      within (RenameContract.covered g.names "pg_namespace" k &&
        (g.names.owners.closedNames?.isNone || k != "pg_temp"))
      need (g.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == k)) "3F000"
      need (g.names.owners.usableSchemas.contains k) "42501") := by
  rfl

private theorem checked (facts : Covers s stock ts rs st)
    (member : r ∈ rs) (gap : absent s stock ts r = true) :
    closedPath st "pg_type" (path r) = .ok () ∧
    RoutineDropContract.checkPath st.graph (path r) = .ok () := by
  have key := (facts.closed r member).1
  rcases r with ⟨_|k,n⟩
  · dsimp only at key
    exact ⟨by simp [closedPath,path,need,within,key,Bind.bind,Except.bind,pure,Except.pure],rfl⟩
  · obtain ⟨schema,openNs⟩ := facts.qualified k n member
    dsimp only at key
    simp only [absent,Bool.and_eq_true,List.all_eq_true] at gap
    have visible := (gap.2 k (List.mem_singleton_self _)).1.1.1
    obtain ⟨usable,existsNs⟩ := facts.present k (List.contains_iff_mem.mp visible.1.1)
    constructor
    · simp [closedPath,path,need,within,key,schema,Bind.bind,Except.bind,pure,Except.pure]
    · change RoutineDropContract.checkPath st.graph [k,n] = _
      rw [qualifiedCheck]
      simp only [need,within,openNs,visible.2,Bool.or_true,Bool.true_and,existsNs,usable,
        Bind.bind,Except.bind,pure,Except.pure,↓reduceIte]

private theorem probe_failed (facts : Covers s stock ts rs st)
    (member : r ∈ rs) (gap : absent s stock ts r = true) :
    probe (nameSlice st cmd) d r = .error (.sql "42704") := by
  obtain ⟨cl,ck⟩ := checked facts member gap
  have miss := failed ck (facts.closed r member).2 (missed facts gap)
  change closedPath (nameSlice st cmd) "pg_type" (path r) = .ok () at cl
  change RoutineDropContract.namedType (nameSlice st cmd).graph (simple r) [] [] =
    .error (.sql "42704") at miss
  simp only [probe,cl,miss,Bind.bind,Except.bind]

private theorem lookup (facts : Covers s stock ts rs st)
    (someRefs : rs ≠ []) (unbound : ∀ r ∈ rs, absent s stock ts r = true) :
    lookupTargets (nameSlice st (command d b c rs)) (command d b c rs) =
      if b then .ok (List.replicate rs.length none) else .error (.sql "42704") := by
  let chk := nameSlice st (command d b c rs)
  let xs := targetLookups chk (command d b c rs)
  have all : ∀ v ∈ xs, v = .error (.sql "42704") := by
    intro v h
    unfold xs at h
    rw [hits] at h
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    exact probe_failed facts mem (unbound r mem)
  have count : xs.length = rs.length := by simp only [xs,hits,List.length_map]
  have ne : xs.isEmpty = false := by
    have notZero : xs.length ≠ 0 := by simp [count,someRefs]
    simpa using notZero
  have someEntries : need (!xs.isEmpty) "42601" = .ok () := by rw [ne];rfl
  have mapped : xs.mapM (resolve b) =
      if b then .ok (List.replicate rs.length none) else .error (.sql "42704") := by
    rw [← count]
    cases b
    · cases h : xs with
      | nil => simp [h] at ne
      | cons x tail =>
        have hx := all x (by simp [h])
        rw [List.mapM_cons,hx]
        rfl
    · exact skipped_map _ (fun x hx => by rw [all x hx];rfl)
  change lookupTargets chk (command d b c rs) = _
  unfold xs at someEntries
  simp only [lookupTargets,someEntries,Bind.bind,Except.bind,pure,Except.pure]
  unfold xs at mapped
  rw [show (command d b c rs).ifExists = b from rfl,mapped]
  cases b
  · rfl
  · simp [command,noAddresses]

/-- Each reference is tied to its exact written position, including
repetitions. A mixed list with even one open name needs more evidence. -/
structure Judgment (s : Snapshot) (stock : List Name) (ts : Catalog) (cmd : ObjectRemoval) where
  valid : NominalContract.WellFormed s
  domain : Bool
  refs : List Ref
  source : cmd = command domain cmd.ifExists cmd.cascade refs
  nonempty : refs ≠ []
  clear : ∀ r ∈ refs, absent s stock ts r = true

def Judgment.paths (j : Judgment s stock ts cmd) := j.refs.map path

theorem Judgment.resolved (j : Judgment s stock ts cmd) (facts : Covers s stock ts j.refs st) :
    lookupTargets (nameSlice st cmd) cmd =
      if cmd.ifExists then .ok (List.replicate j.paths.length none) else .error (.sql "42704") := by
  conv => lhs; rw [j.source]
  simp only [paths,List.length_map]
  exact lookup facts j.nonempty j.clear

private theorem Judgment.ordinary (j : Judgment s stock ts cmd) : concurrent? cmd = none := by
  rw [j.source]
  rfl

theorem Judgment.missing (j : Judgment s stock ts cmd) (required : cmd.ifExists = false)
    (facts : Covers s stock ts j.refs st) : transition st cmd = .error (.sql "42704") :=
  lookup_refusal j.ordinary rfl (by simpa [required] using j.resolved facts)

theorem Judgment.refuse (j : Judgment s stock ts cmd) (required : cmd.ifExists = false)
    (facts : Covers s stock ts j.refs st) : ¬ Nonempty (Certificate (some st) cmd) :=
  noCertificate (j.missing required facts)

theorem Judgment.skip (j : Judgment s stock ts cmd) (guarded : cmd.ifExists = true)
    (facts : Covers s stock ts j.refs st) :
    transition st cmd = .ok ⟨st,List.replicate j.paths.length none,[]⟩ := by
  apply lookup_skipped j.ordinary rfl
  · simpa [guarded] using j.resolved facts
  · rw [noAddresses]; rfl
  · rw [j.source]
    cases j.refs with
    | nil => rfl
    | cons a rest =>
      cases rest
      · simp [arrayRoot,command,guarded]
      · rfl

/-- Certificates coincide with the guarded skip on every legal completion.
Actual deletion would require a type that contradicts namespace closure. -/
theorem Judgment.possible_iff (j : Judgment s stock ts cmd) (facts : Covers s stock ts j.refs st) :
    Nonempty (Certificate (some st) cmd) ↔ cmd.ifExists = true ∧ legal st = true := by
  constructor
  · rintro ⟨proof⟩
    cases flag : cmd.ifExists
    · exact False.elim (j.refuse flag facts ⟨proof⟩)
    · obtain ⟨_,same,input,_⟩ := proof
      cases same
      exact ⟨rfl,input⟩
  · rintro ⟨flag,wf⟩
    exact ⟨⟨st,rfl,wf,_,j.skip flag facts,wf⟩⟩

end SQLean.ObjectDropContract.Nominal
