import SQLean.PLpgSQL.DomainChecks
import SQLean.TableNamespace

/-! Inheritance of domain constraints in PL/pgSQL locals and function calls.
PostgreSQL collects one NOT NULL condition for the whole ancestry before
evaluating CHECK predicates, starting with the innermost domain. -/
namespace SQLean.PLpgSQL.DomainLayers
open Advanced ValueEntry DomainChecks
open Lean (Json toJson)

structure Layer (f : Form) where
  notNull : Bool
  tests : List (Test f)

/-- Keep this list in base-to-derived order. -/
def combine (layers : List (Layer f)) : Layer f :=
  ⟨layers.any (·.notNull), layers.flatMap (·.tests)⟩

def Layer.permits (layer : Layer f) (v : f.Value) :=
  Admitted layer.notNull layer.tests v

theorem combine_iff (layers : List (Layer f)) (v : f.Value) :
    Admitted (combine layers).notNull (combine layers).tests v ↔ ∀ l ∈ layers, l.permits v := by
  simp only [Layer.permits,Admitted,combine,List.any_eq_true,List.mem_flatMap]
  constructor
  · rintro ⟨nn,checks⟩ l hl
    exact ⟨fun h => nn ⟨l,hl,h⟩,fun t ht => checks t ⟨l,hl,ht⟩⟩
  · intro ok
    constructor
    · rintro ⟨l,hl,h⟩
      exact (ok l hl).1 h
    · rintro t ⟨l,hl,ht⟩
      exact (ok l hl).2 t ht

/-- An inherited NOT NULL takes precedence even if another layer's
CHECK would reject NULL with a different SQLSTATE. -/
theorem null_priority (layers : List (Layer f)) (v : f.Value)
    (empty : isNull f v = true) (bound : l ∈ layers) (required : l.notNull = true) :
    DomainChecks.check (combine layers).notNull (combine layers).tests v = some "23502" := by
  have witness : layers.any (·.notNull) = true := List.any_eq_true.mpr ⟨l,bound,required⟩
  simp [DomainChecks.check,combine,witness,empty]

theorem returned_iff (layers : List (Layer f)) (args : f.Args) (result : f.Value) :
    run f (DomainChecks.check (combine layers).notNull (combine layers).tests) args = .ok result ↔
      (writes f args).2 = result ∧
      ∀ v ∈ (writes f args).1 ++ [(writes f args).2], ∀ l ∈ layers, l.permits v := by
  rw [returned]
  simp only [combine_iff]

theorem local_iff (layers : List (Layer f)) (pos : Nat) (values : List f.Value) :
    firstRefusal (combine layers).notNull (combine layers).tests pos values = none ↔
      ∀ v ∈ values, ∀ l ∈ layers, l.permits v := by
  rw [accepts_all]
  simp only [combine_iff]

private def layer? (f : Form) (doc : Json) : Option (Name × List Name × Layer f) := do
  let name ← (doc.getObjValAs? String "name").toOption
  let nn ← (doc.getObjValAs? Bool "notNull").toOption
  let checks ← (doc.getObjValAs? (List String) "checks").toOption
  guard (TableNamespace.idOK name && InitialCatalog.hasType? none name == some false &&
    doc == Json.mkObj [("name",toJson name),("notNull",toJson nn),
      ("checks",toJson checks),("default",.null)])
  let bound ← checks.mapM (DomainChecks.expression? f)
  return (name,bound.filterMap Prod.fst,⟨nn,bound.map Prod.snd⟩)

/-- The target is first in the descriptor, followed by its direct parent
and so on down to the domain over the given stock base. Require distinct
names, including among helper definitions in separate layers. -/
def compile? (target : Name) (f : Form) (doc : Json) : Option (Layer f) := do
  if let some checks := (doc.getObjValAs? (List String) "checks").toOption then
    let nn ← (doc.getObjValAs? Bool "notNull").toOption
    guard (doc == Json.mkObj [("schema","public"),("layers",toJson [target]),
      ("baseOid",toJson f.baseOid),("typmod",toJson (-1 : Int)),("notNull",toJson nn),
      ("checks",toJson checks),("default",.null)])
    return ⟨nn,← DomainChecks.compile? f checks⟩
  let layers ← (doc.getObjVal? "layers" >>= Json.getArr?).toOption
  guard (doc == Json.mkObj [("schema","public"),("layers",.arr layers),
    ("baseOid",toJson f.baseOid),("typmod",toJson (-1 : Int))])
  let parsed ← layers.toList.mapM (layer? f)
  let names := parsed.map Prod.fst
  guard (names.head? == some target && names.Nodup && (parsed.flatMap (·.2.1)).Nodup)
  return combine (parsed.reverse.map (·.2.2))

end SQLean.PLpgSQL.DomainLayers
