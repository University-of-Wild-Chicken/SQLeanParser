import SQLean.IndexContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.IndexContract
open Advanced SelectContract

private def require (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

private def analyze (profile : Profile) (tables : Catalog) (state : State) (cmd : CreateIndex) (table : CatalogTable)
    (target : tables.filter (matchesTarget cmd) = [table]) :
    Except Failure {e // DefinitionValid profile tables state cmd table e} := do
  let ⟨method⟩ ← require (cmd.method.getD "btree" = "btree") (unsupported "index_method" "This index profile covers built-in B-tree")
  let ⟨offline⟩ ← require (cmd.concurrently = false) (unsupported "index_concurrent" "Concurrent index creation requires transaction and multi-phase index state")
  let ⟨arity⟩ ← require (cmd.keys ≠ [] ∧ cmd.keys.length + cmd.includes.length ≤ 32)
    (invalid "index_arity" "Require at least one key and at most 32 key and INCLUDE attributes")
  let visible := table.columns.map Column.name
  unless (cmd.keys.map IndexColumn.name ++ cmd.includes).all visible.contains do
    throw (invalid "index_column" "An index attribute is missing from the target table")
  let ⟨payload⟩ ← require (cmd.includes.all (fun n => table.columns.any (fun c => c.name == n)) = true)
    (invalid "index_include" "Missing INCLUDE attribute")
  for k in cmd.keys do
    if let some column := table.columns.find? (fun c => c.name == k.name) then
      if let some base := concreteType column.type then
        if k.opclass.isNone && base == .json then throw (invalid "index_opclass" "JSON has no default B-tree operator class")
        if k.collation.isSome && !base.collatable then throw (invalid "index_collation" "Column type does not support collation")
        if let some path := k.collation then
          if (profile.collations.lookup path).isNone then throw (invalid "index_collation" "Collation missing from the supplied environment")
  match keys : cmd.keys.mapM (resolveKey profile table) with
  | none => throw (unsupported "index_key" "A key needs a supported built-in B-tree operator class and a resolved collation")
  | some ks =>
    match allocated : indexName tables state table cmd with
    | none => throw (unsupported "index_allocation" "A fresh index name could not be allocated")
    | some n =>
      let ⟨name⟩ ← require (ordinaryName (object table n) = true) (unsupported "index_name" "Require a representable name in an ordinary namespace")
      return ⟨⟨table.schema.getD "public", n, table.name, cmd.unique, cmd.nullsNotDistinct.getD false, ks, cmd.includes, "btree", true⟩,
        ⟨target, method, offline, arity, payload, keys, allocated, name, rfl⟩⟩

private def checkIn (profile : Profile) (tables : Catalog) (state : State) (cmd : CreateIndex) :
    Except Failure (Certificate profile tables (some state) cmd) := do
  let ⟨initial⟩ ← require (inventory profile tables state = true) (unsupported "index_inventory" "Supply complete, consistent relation names, key indexes and standalone-index descriptors")
  let ⟨before⟩ ← checkEnvironment profile tables []
  match target : tables.filter (matchesTarget cmd) with
  | [table] =>
    let ⟨entry, valid⟩ ← analyze profile tables state cmd table target
    match occupied : (objectNames tables state).contains (object table entry.name) with
    | true =>
      let ⟨skip⟩ ← require (cmd.ifNotExists = true) (invalid "index_duplicate" "Index name already belongs to a relation")
      return ⟨state, rfl, false, entry, tables, state, initial, initial, ⟨before.wellFormed, before.collations, before.supported⟩,
        ⟨before.wellFormed, before.collations, before.supported⟩, .skip valid skip occupied⟩
    | false =>
      let next := updatedTables tables table entry
      let after := {state with indexes := state.indexes ++ [entry]}
      let ⟨last⟩ ← require (inventory profile next after = true) (unsupported "index_successor" "Cannot certify the successor index inventory")
      let ⟨env⟩ ← checkEnvironment profile next []
      return ⟨state, rfl, true, entry, next, after, initial, last, ⟨before.wellFormed, before.collations, before.supported⟩,
        ⟨env.wellFormed, env.collations, env.supported⟩, .create valid occupied⟩
  | _ => throw (invalid "index_relation" "The index target does not resolve to one declared base table")

def check (profile : Profile) (tables : Catalog) (environment : Option State) (cmd : CreateIndex) (fuel : Nat := 1024) :
    Except Failure (Certificate profile tables environment cmd) := do
  if fuel == 0 then throw exhausted
  match h : environment with
  | none => throw (unsupported "index_environment" "Supply indexState with indexes and otherRelations")
  | some s => return h ▸ (← checkIn profile tables s cmd)

end SQLean.IndexContract
