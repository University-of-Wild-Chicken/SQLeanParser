import SQLean.CatalogObjectContract.Lookup

/-! The three supported owner inventories expose the same pg_class and
pg_tablespace keys. They do not close columns, inheritance or persistence. -/
namespace SQLean.RelationOwnerLookup
open Advanced ObjectOwnerContract

structure Hit where
  schema : Name
  name : Name
  kind : String
  owned : Bool
  superuser : Bool
  deriving Repr, BEq

def inventory? (source : String) : Option State := do
  let o ← CatalogObjectContract.Lookup.typeOwner? source
  -- A contradiction about the connected database admits no completion.
  guard (!closed o "pg_database" o.database ||
    o.objects.any (fun r => r.catalog == "pg_database" && r.name == o.database))
  return o

def path (o : State) (schema : Option Name) := (schema.map List.singleton).getD o.searchPath

def row (o : State) (ns n : Name) : Option Object :=
  o.objects.find? fun r => r.catalog == "pg_class" && r.schema == some ns && r.name == n

private def project? (o : State) (n : Name) (obj : Object) : Option Hit := do
  let ns ← obj.schema
  guard (obj.oid ≥ 16384 && !ns.startsWith "pg_" &&
    ["r","p","v","m","f","i","I","S"].contains obj.kind)
  let actor ← o.roles.find? (·.name == o.actor)
  let owner ← o.roles.find? (·.name == obj.owner)
  return ⟨ns,n,obj.kind,actor.superuser || actor.name == owner.name || owner.inherited,actor.superuser⟩

/-- A missing key is meaningful only on a closed, usable path. Never use
the owner bit for a system catalog, temporary table or anonymous row. -/
def lookup? (o : State) (database schema : Option Name) (n : Name) : Option (Option Hit) :=
  if database.all (· == o.database) && closed o "pg_class" n &&
    (path o schema).all (fun ns => o.usableSchemas.contains ns &&
      ns != "pg_temp" && !ns.startsWith "pg_temp_") then
    match (path o schema).findSome? (fun ns => row o ns n) with
    | none => some none
    | some obj => (project? o n obj).map some
  else none

/-- A hit comes from the first matching schema. An owner privilege
may be effective through inheritance even when the role names differ. -/
theorem found (present : lookup? o db schema n = some (some hit)) :
    closed o "pg_class" n = true ∧ ∃ obj actor owner,
      (path o schema).findSome? (fun ns => row o ns n) = some obj ∧
      obj.schema = some hit.schema ∧ hit.kind = obj.kind ∧ hit.name = n ∧
      o.roles.find? (·.name == o.actor) = some actor ∧
      o.roles.find? (·.name == obj.owner) = some owner ∧
      hit.superuser = actor.superuser ∧
      hit.owned = (actor.superuser || actor.name == owner.name || owner.inherited) := by
  unfold lookup? at present
  split at present
  · rename_i valid
    simp only [Bool.and_eq_true] at valid
    refine ⟨valid.1.2,?_⟩
    split at present
    · simp at present
    · rename_i obj first
      simp only [Option.map_eq_some_iff,Option.some.injEq] at present
      obtain ⟨result,projected,rfl⟩ := present
      simp only [project?,Bind.bind,Option.bind_eq_some_iff] at projected
      obtain ⟨ns,nsEq,_,_,a,aEq,b,bEq,eq⟩ := projected
      cases eq
      exact ⟨obj,a,b,first,nsEq,rfl,rfl,aEq,bEq,rfl,rfl⟩
  · contradiction

theorem absent (missing : lookup? o db schema n = some none) :
    closed o "pg_class" n = true ∧ ∀ ns ∈ path o schema, row o ns n = none := by
  unfold lookup? at missing
  split at missing
  · rename_i valid
    simp only [Bool.and_eq_true] at valid
    refine ⟨valid.1.2,?_⟩
    split at missing
    · rename_i miss
      simpa using miss
    · simp at missing
  · contradiction

/-- Any completion covering all pg_class matches in each usable schema
agrees on absence, even if it contains additional unrelated relations. -/
theorem no_row {α : Type} (missing : lookup? o db schema n = some none)
    (full : Name → Option α)
    (covers : ∀ ns ∈ path o schema, ∀ r, full ns = some r → (row o ns n).isSome) :
    (path o schema).findSome? full = none := by
  rw [Option.eq_none_iff_forall_not_mem]
  intro r found
  obtain ⟨_,ns,_,member,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  have visible : ns ∈ path o schema := by simp [member]
  have seen := covers ns visible r hit
  rw [(absent missing).2 ns visible] at seen
  contradiction

def spaces? (o : State) (src dst : Name) : Option (List Name × Bool) := do
  guard (closed o "pg_tablespace" src && closed o "pg_tablespace" dst)
  let actor ← o.roles.find? (·.name == o.actor)
  return ((o.objects.filter (·.catalog == "pg_tablespace")).map (·.name),actor.superuser)

end SQLean.RelationOwnerLookup
