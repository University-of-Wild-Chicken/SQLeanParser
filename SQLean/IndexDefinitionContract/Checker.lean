import SQLean.IndexDefinitionContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.IndexDefinitionContract
open Advanced SelectContract

private def sql (code : String) := invalid ("postgresql." ++ code) "PostgreSQL rejected the index definition"
private def gap (why : String) := unsupported "index_definition.context" why
private def failure : Issue → Failure | .sql code => sql code | .outside why => gap why

private def get {α : Type} (r : Result α) : Except Failure {v // r = .ok v} :=
  match r with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error (failure e)

private def needProof (q : Prop) [Decidable q] (err : Failure) : Except Failure (PLift q) :=
  if h : q then .ok ⟨h⟩ else .error err

private def checkIn (p : Profile) (tabs : Catalog) (st : IndexContract.State) (l : Layout) (c : CreateIndexDefinition)
    (fuel : Nat) : Except Failure (Certificate p tabs (some st) (some l) c) := do
  let ⟨inventory⟩ ← needProof (IndexContract.inventory p tabs st = true) (gap "Incomplete relation inventory")
  let ⟨layoutOK⟩ ← needProof (legalLayout l = true) (gap "Incomplete effective tablespace inventory")
  let ⟨env⟩ ← checkEnvironment p tabs []
  let ⟨(),prepared⟩ ← get (prep l c)
  match binds : tabs.filter (IndexContract.matchesTarget (intent c)) with
  | [t] =>
    let src ← checkSource fuel p tabs [] [] (some (source c))
    let ⟨sourceUses⟩ ← needProof (src.uses = []) (gap "Source parameters")
    -- transformExpr rejects direct illegal contexts before type projection.
    -- For nested operator or function trees, type resolution precedes volatility.
    let es := c.keys.map keyExpr ++ c.predicate.toList
    for e in es do
      match e with
      | .setToDefault | .countAll | .rowNumber .. | .scalarQuery .. | .arrayQuery .. | .exists .. =>
        let _ ← get (immutable t fuel e)
      | _ => pure ()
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
  | [] => throw (sql "42P01")
  | _ => throw (gap "Ambiguous table catalog")

def check (p : Profile) (tabs : Catalog) (st : Option IndexContract.State) (l : Option Layout)
    (c : CreateIndexDefinition) (fuel : Nat) : Except Failure (Certificate p tabs st l c) := do
  if fuel == 0 then throw exhausted
  match h : st, hl : l with
  | some before,some layout => return h ▸ hl ▸ (← checkIn p tabs before layout c fuel)
  | _,_ => throw (gap "Supply indexState and indexLayout for this index definition")

end SQLean.IndexDefinitionContract
