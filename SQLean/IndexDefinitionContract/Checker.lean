import SQLean.IndexDefinitionContract.Spec
import SQLean.StoredTransform

namespace SQLean.IndexDefinitionContract
open Advanced SelectContract

private def sql (code : String) := invalid ("postgresql." ++ code) "PostgreSQL rejected the index definition"
private def gap (why : String) := unsupported "index_definition.context" why
private def failure : Issue → Failure | .sql code => sql code | .outside why => gap why

private def get {α : Type} (r : Result α) : Except Failure {v // r = .ok v} :=
  match r with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error (failure e)

private def needProof (q : Prop) [Decidable q] (err : Failure) : Except Failure (PLift q) :=
  if h : q then .ok ⟨h⟩ else .error err

/-- ComputeIndexAttrs walks the keys and then INCLUDE. Opclass options
are validated after the attribute pass. A missing class is distinguishable
from an unknown overload only with a complete name projection. -/
private def inspectFields (p : Profile) (scope : Scope) (t : CatalogTable) (c : CreateIndexDefinition)
    (fuel : Nat) (names : Option StoredTransform.Names) : Except Failure Unit := do
  let method := c.method.getD "btree"
  unless method == "btree" || method == "hash" do return ()
  for k in c.keys do
    if let .column n := k.term then
      unless t.columns.any (·.name == n) do
        if StoredTransform.userField n then throw (sql "42703")
        throw (gap "System attribute key")
    let _ ← get (immutableKey t fuel k)
    let r ← checkStoredItems fuel p scope [.expression (keyExpr k) none]
    let [out] := r.output | throw (gap "Single-key output")
    if let some ns := k.collation then
      if let [coll] := ns then
        if names.any (·.missing StoredTransform.Names.collations coll) then
          if (p.collations.lookup ns).isSome then
            throw (invalid "index_definition.environment" "Inconsistent collation name inventory")
          throw (sql "42704")
      unless (p.collations.lookup ns).isSome do throw (gap "Collation lookup")
      unless out.type.base.collatable do throw (sql "42804")
    let cls := keyClass method out.type.base k.opclass
    -- storedNames.btreeClasses is not an inventory of hash classes.
    if let some s := names.filter (fun _ => method == "btree") then
      if let some code := k.opclass.bind s.classFailure then
        if cls.isOk then throw (invalid "index_definition.environment" "Inconsistent btree class inventory")
        throw (sql code)
    let _ ← get cls
  for k in c.includes do
    let .column n := k.term | throw (sql "0A000")
    unless t.columns.any (·.name == n) do
      if StoredTransform.userField n then throw (sql "42703")
      throw (gap "System attribute in INCLUDE")
    let _ ← get (includeAttr t k)

private def checkIn (p : Profile) (tabs : Catalog) (st : IndexContract.State) (l : Layout) (c : CreateIndexDefinition)
    (fuel : Nat) (names : Option StoredTransform.Names) : Except Failure (Certificate p tabs (some st) (some l) c) := do
  let ⟨inventory⟩ ← needProof (IndexContract.inventory p tabs st = true) (gap "Incomplete relation inventory")
  let ⟨layoutOK⟩ ← needProof (legalLayout l = true) (gap "Incomplete effective tablespace inventory")
  unless names.all (fun s => s.database == l.database && s.legal tabs) do
    throw (invalid "index_definition.environment" "Inconsistent stored name inventory")
  let ⟨env⟩ ← checkEnvironment p tabs []
  if c.concurrently then throw (gap "multi-transaction concurrent index build")
  unless c.target.database.all (· == l.database) do throw (sql "0A000")
  match binds : tabs.filter (IndexContract.matchesTarget (intent c)) with
  | [t] =>
    let src ← checkSource fuel p tabs [] [] (some (source c))
    let ⟨sourceUses⟩ ← needProof (src.uses = []) (gap "Source parameters")
    -- transformIndexStmt visits the predicate and expression keys
    -- before the tablespace, AM options and bare attribute names.
    if let some e := c.predicate then
      StoredTransform.check p src.scope fuel e names true
    for k in c.keys do
      if let .expression e := k.term then
        StoredTransform.check p src.scope fuel e names
    let ⟨(),prepared⟩ ← get (prep l c)
    if let some predicate := c.predicate then
      let _ ← get (immutable t fuel predicate)
    let _ ← get (storage (c.method.getD "btree") c.storage)
    inspectFields p src.scope t c fuel names
    let fields ← checkStoredItems fuel p src.scope (items c)
    let ⟨uses⟩ ← needProof (fields.uses = []) (sql "42P02")
    let ⟨(),volatility⟩ ← get (immutableAll t c fuel)
    let ⟨entry,compiled⟩ ← get (compile p tabs st l t c fields.output)
    let present := (IndexContract.objectNames tabs st).contains (IndexContract.object t entry.name)
    let ⟨conditional⟩ ← needProof ((!present) = true ∨ c.ifNotExists = true) (sql "42P07")
    let next := if !present then after tabs st t entry c else (tabs,st)
    let ⟨afterOK⟩ ← needProof (IndexContract.inventory p next.1 next.2 = true) (gap "Unsupported successor inventory")
    return ⟨st,l,⟨rfl,rfl⟩,inventory,layoutOK,⟨env.wellFormed,env.supported,env.collations⟩,
      t,binds,prepared,fuel,volatility,src.scope,sourceUses ▸ src.valid,fields.output,uses ▸ fields.valid,
      entry,compiled,!present,by simp [present],conditional,next.1,next.2,rfl,afterOK⟩
  | [] =>
    if names.any (·.relations.contains c.target.name) then
      throw (gap "A relation with this spelling needs schema and kind resolution")
    throw (sql "42P01")
  | _ => throw (gap "Ambiguous table catalog")

def check (p : Profile) (tabs : Catalog) (st : Option IndexContract.State) (l : Option Layout)
    (c : CreateIndexDefinition) (fuel : Nat) (names : Option StoredTransform.Names := none) :
    Except Failure (Certificate p tabs st l c) := do
  if fuel == 0 then throw exhausted
  match h : st, hl : l with
  | some before,some layout => return h ▸ hl ▸ (← checkIn p tabs before layout c fuel names)
  | _,_ => throw (gap "Supply indexState and indexLayout for this index definition")

end SQLean.IndexDefinitionContract
