import SQLean.ObjectDropContract.Spec
import SQLean.ClosedAlter.Spec

/-! DROP resolves relation roots and the parents of attached objects before
dependency traversal. Extra metadata can change which error comes first.
Only an entirely absent unqualified list can skip without schema checks. -/
namespace SQLean.ClosedDrop
open Advanced SelectContract ObjectDropContract

def Covers (ts : Catalog) (stock : List Name) (s : State) (cmd : ObjectRemoval) :=
  ∀ (ns : Option Name) (n : Name), ns.toList ++ [n] ∈ relationPaths cmd →
    ∀ o ∈ s.graph.names.owners.objects, o.catalog = "pg_class" →
      o.schema ∈ (ClosedAlter.path ns s.graph.names.owners.searchPath).map some →
      ClosedAlter.Represented ts stock o.name

private theorem absent {ns : Option Name} {n : Name}
    (complete : Covers ts stock s cmd)
    (mem : ns.toList ++ [n] ∈ relationPaths cmd)
    (missing : ClosedAlter.Absent ts stock n) :
    relationLookup s (ns.toList ++ [n]) = none := by
  let owners := s.graph.names.owners
  let candidates := fun scope => owners.objects.filter fun o =>
    o.catalog == "pg_class" && o.schema == scope && o.name == n && true
  have no : ((ClosedAlter.path ns owners.searchPath).map some |>.map candidates).find? (!·.isEmpty) = none := by
    apply List.find?_eq_none.mpr
    intro rows member
    obtain ⟨scope,hs,rfl⟩ := List.mem_map.mp member
    have empty : candidates scope = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro o ho hit
      simp only [Bool.and_eq_true,beq_iff_eq] at hit
      exact missing.excludes (hit.1.2 ▸ complete ns n mem o ho hit.1.1.1 (hit.1.1.2.symm ▸ hs))
    simp [empty]
  change ObjectOwnerContract.lookup owners "pg_class" true _ _ = none
  cases ns with
  | none =>
    change (owners.searchPath.map some |>.map candidates).find? (!·.isEmpty) = none at no
    simp only [ObjectOwnerContract.lookup,Option.toList_none,List.nil_append,↓reduceIte,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some]
    rw [no]
    rfl
  | some k =>
    change ([some k].map candidates).find? (!·.isEmpty) = none at no
    by_cases ok : owners.usableSchemas.contains k = true
    · simp only [ObjectOwnerContract.lookup,Option.toList_some,List.cons_append,List.nil_append,
        Bool.true_and,ok,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
      rw [no]
      rfl
    · simp at ok; simp [ObjectOwnerContract.lookup,guard,ok]

inductive Judgment (ts : Catalog) (stock : List Name) (cmd : ObjectRemoval) : Prop where
  | refused (unguarded : cmd.ifExists = false) (ns : Option Name) (n : Name)
      (target : ns.toList ++ [n] ∈ relationPaths cmd) (missing : ClosedAlter.Absent ts stock n) :
      Judgment ts stock cmd
  | skipped (guarded : cmd.ifExists = true) (ordinary : modeConflict cmd = false)
      (nonempty : relationPaths cmd ≠ [])
      (all : ∀ p ∈ relationPaths cmd, ∃ n, p = [n] ∧ ClosedAlter.Absent ts stock n) :
      Judgment ts stock cmd

theorem Judgment.excludes (j : Judgment ts stock cmd) (complete : Covers ts stock s cmd)
    (plain : cmd.ifExists = false) : ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨cert⟩
  cases j with
  | refused _ ns n target missing =>
    exact cert.requiresRelation plain target (absent complete target missing)
  | skipped bad => simp [plain] at bad

theorem Judgment.unchanged (j : Judgment ts stock cmd) (complete : Covers ts stock s cmd)
    (guard : cmd.ifExists = true)
    (closed : ∀ n, [n] ∈ relationPaths cmd → s.closedNames.contains ("pg_class",n) = true)
    (entry : (concurrent? cmd).isSome → s.inTransactionBlock = some false) :
    transition s cmd = .ok ⟨s,List.replicate (relationPaths cmd).length none,[]⟩ := by
  cases j with
  | refused bad => simp [guard] at bad
  | skipped _ mode nonempty all =>
    apply skipRelations mode entry guard nonempty
    intro p mem
    obtain ⟨n,rfl,free⟩ := all p mem
    exact ⟨n,rfl,closed n mem,absent (ns := none) complete mem free⟩

open RoutineDropContract (Address)

/-- Exact path checks for a qualified name. This is the reduction of the
full routine name path checker, before its relation-specific caller
handles IF EXISTS. -/
private theorem twoParts (s : State) (k n : Name) :
    RoutineDropContract.checkPath s.graph [k,n] = (do
      within (RenameContract.covered s.graph.names "pg_namespace" k &&
        (s.graph.names.owners.closedNames?.isNone || k != "pg_temp"))
      need (s.graph.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == k)) "3F000"
      need (s.graph.names.owners.usableSchemas.contains k) "42501") := by
  rfl

def pathClosed (s : State) : List Name → Prop
  | [n] => ("pg_class",n) ∈ s.closedNames
  | [k,n] =>
    ("pg_class",n) ∈ s.closedNames ∧
    ("pg_namespace",k) ∈ s.closedNames ∧
    RenameContract.covered s.graph.names "pg_namespace" k = true ∧ k ≠ "pg_temp"
  | _ => False

def canSkip (s : State) : List Name → Bool
  | [k,_] => !(s.graph.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == k)) ||
             s.graph.names.owners.usableSchemas.contains k
  | _ => true

private theorem missResult {s : State} {p : List Name}
    (closed : pathClosed s p) (missing : relationLookup s p = none)
    (f : List Name → Result Address)
    (kind : (∃ k g, f = fun q => namedTarget s (some k) q >>= g) ∨
            (∃ k n, f = fun q => attachedObject s k q n)) :
    resolve true (f p) =
      if canSkip s p then .ok none else .error (.sql "42501") := by
  unfold relationLookup at missing
  suffices (∃ code, RoutineDropContract.checkPath s.graph p = .error (.sql code) ∧
      closedPath s "pg_class" p = .ok () ∧
      resolve true (.error (.sql code)) =
        (if canSkip s p then .ok none else .error (.sql "42501"))) ∨
      RoutineDropContract.checkPath s.graph p = .ok () ∧
      closedPath s "pg_class" p = .ok () ∧ canSkip s p = true by
    obtain ⟨c,ck,cl,why⟩|⟨ck,cl,why⟩ := this
    · rcases kind with ⟨k,g,rfl⟩ | ⟨k,n,rfl⟩ <;>
        simpa only [namedTarget,attachedObject,Option.isSome_some,↓reduceIte,ck,cl,
          Bind.bind,Except.bind,pure,Except.pure] using why
    · rcases kind with ⟨k,g,rfl⟩ | ⟨k,n,rfl⟩
      · cases k <;> simp only [namedTarget,Option.isSome_some,↓reduceIte,ck,cl,missing,
          why,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] <;> rfl
      · simp only [attachedObject,ck,cl,missing,why,↓reduceIte,Bind.bind,Except.bind,
          throw,throwThe,MonadExceptOf.throw]
        rfl
  match p with
  | [n] =>
    refine .inr ⟨rfl,?_,rfl⟩
    simp only [pathClosed] at closed
    simp [closedPath,closed,need,within,Bind.bind,Except.bind,pure,Except.pure]
  | [k,n] =>
    obtain ⟨cl,ns,cv,nt⟩ := closed
    have cp : closedPath s "pg_class" [k,n] = .ok () := by
      simp [closedPath,cl,ns,need,within,Bind.bind,Except.bind,pure,Except.pure]
    rw [twoParts]
    cases existsNs : s.graph.names.owners.objects.any (fun o => o.catalog == "pg_namespace" && o.name == k) with
    | false =>
      refine .inl ⟨"3F000",?_,cp,?_⟩
      · simp [within,need,cv,nt,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      · simp only [canSkip,existsNs]; rfl
    | true =>
      cases access : s.graph.names.owners.usableSchemas.contains k with
      | false =>
        refine .inl ⟨"42501",?_,cp,?_⟩
        · simp [within,need,cv,nt,Bind.bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
        · simp only [canSkip,existsNs,access]; rfl
      | true =>
        refine .inr ⟨?_,cp,?_⟩
        · simp [within,need,cv,nt,Bind.bind,Except.bind,pure,Except.pure]
        · simp only [canSkip,existsNs,access]; rfl
  | [] | _ :: _ :: _ :: _ => contradiction

private theorem walk {s : State} (ps : List (List Name))
    (f : List Name → Result Address)
    (all : ∀ p ∈ ps, resolve true (f p) =
      if canSkip s p then .ok none else .error (.sql "42501")) :
    (ps.map f).mapM (resolve true) =
    if ps.all (canSkip s) then .ok (List.replicate ps.length none) else .error (.sql "42501") := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have tail := ih (fun q mem => all q (by simp [mem]))
    cases first : canSkip s p <;> cases nexts : rest.all (canSkip s) <;>
      simp [List.mapM_cons,all p (by simp),first,nexts,tail,List.replicate_succ,
        Bind.bind,Except.bind,pure,Except.pure]

private theorem lookup {s : State} {cmd : ObjectRemoval}
    (guarded : cmd.ifExists = true) (nonempty : relationPaths cmd ≠ [])
    (closed : ∀ p ∈ relationPaths cmd, pathClosed s p)
    (missing : ∀ p ∈ relationPaths cmd, relationLookup s p = none) :
    lookupTargets s cmd =
      if (relationPaths cmd).all (canSkip s) then
        .ok (List.replicate (relationPaths cmd).length none)
      else .error (.sql "42501") := by
  have mapped : (targetLookups s cmd).mapM (resolve true) =
      if (relationPaths cmd).all (canSkip s) then
        .ok (List.replicate (relationPaths cmd).length none)
      else .error (.sql "42501") := by
    unfold relationPaths at *
    unfold targetLookups
    cases h : cmd.targets <;> simp only [h] at nonempty closed missing <;> try contradiction
    case relations k con ps =>
      apply walk
      exact fun p mem => missResult (closed p mem) (missing p mem) _ (.inl ⟨k,_,rfl⟩)
    case attached k p n =>
      exact walk [p] (fun q => attachedObject s k q n) fun x mem =>
        missResult (closed x mem) (missing x mem) _ (.inr ⟨k,n,rfl⟩)
  have length : (targetLookups s cmd).length = (relationPaths cmd).length := by
    unfold relationPaths at nonempty
    cases h : cmd.targets <;> simp [h,relationPaths,targetLookups] at nonempty ⊢
  have somePaths : (targetLookups s cmd).isEmpty = false := by
    have : (targetLookups s cmd).length ≠ 0 := by simp [length,nonempty]
    simpa using this
  simp only [lookupTargets,somePaths,guarded,mapped,need,Bool.not_false,
    ↓reduceIte,Bind.bind,Except.bind,pure,Except.pure]
  by_cases ok : (relationPaths cmd).all (canSkip s) = true
  · simp only [ok,↓reduceIte,noAddresses]
    split <;> rfl
  · rw [ite_eq_right ok]

/-- A guarded list of absent relations, with at least one explicit schema. -/
structure Qualified (ts : Catalog) (stock : List Name) (cmd : ObjectRemoval) : Prop where
  guarded : cmd.ifExists = true
  ordinary : concurrent? cmd = none
  qualified : ∃ k n, [k,n] ∈ relationPaths cmd
  all : ∀ p ∈ relationPaths cmd, ∃ (ns : Option Name) (n : Name),
    p = ns.toList ++ [n] ∧ ClosedAlter.Absent ts stock n

/-- The graph never changes. Missing schemas and accessible schemas skip.
A denied explicit schema still gives 42501, regardless of list position.
The transaction and ledger hypotheses keep all other errors out of scope. -/
theorem Qualified.step (j : Qualified ts stock cmd) (complete : Covers ts stock s cmd)
    (closed : ∀ p ∈ relationPaths cmd, pathClosed s p) :
    transition s cmd =
      if (relationPaths cmd).all (canSkip s) then
        .ok ⟨s,List.replicate (relationPaths cmd).length none,[]⟩
      else .error (.sql "42501") := by
  obtain ⟨k,n,mem⟩ := j.qualified
  have nonempty : relationPaths cmd ≠ [] := by intro h; simp [h] at mem
  have miss : ∀ p ∈ relationPaths cmd, relationLookup (nameSlice s cmd) p = none := by
    intro p hp
    obtain ⟨ns,m,rfl,abs⟩ := j.all p hp
    exact absent complete hp abs
  have closed' : ∀ p ∈ relationPaths cmd, pathClosed (nameSlice s cmd) p := by
    intro p hp
    obtain ⟨ns,m,rfl,_⟩ := j.all p hp
    cases ns <;> exact closed _ hp
  have same : canSkip (nameSlice s cmd) = canSkip s := by
    funext path
    match path with
    | [_ , _] | [] | [_] | _ :: _ :: _ :: _ => rfl
  have result := lookup j.guarded nonempty closed' miss
  rw [same] at result
  split
  next ok =>
    rw [ite_eq_left ok] at result
    apply lookup_skipped j.ordinary rfl result
    · rw [noAddresses]; rfl
    · unfold relationPaths at nonempty
      cases h : cmd.targets <;> simp [arrayRoot,h] at nonempty ⊢
  next denied =>
    rw [ite_eq_right denied] at result
    exact lookup_refusal j.ordinary rfl result

theorem Qualified.exact (j : Qualified ts stock cmd) (complete : Covers ts stock s cmd)
    (valid : legal s = true) (closed : ∀ p ∈ relationPaths cmd, pathClosed s p) :
    Nonempty (Certificate (some s) cmd) ↔ (relationPaths cmd).all (canSkip s) = true := by
  have result := j.step complete closed
  constructor
  · intro cert
    by_cases h : (relationPaths cmd).all (canSkip s) = true
    · exact h
    rw [ite_eq_right h] at result
    exact False.elim (noCertificate result cert)
  · intro ok
    rw [ite_eq_left ok] at result
    exact ⟨⟨s,rfl,valid,_,result,valid⟩⟩

end SQLean.ClosedDrop
