import SQLean.CursorContract.Dependencies
import SQLean.CopyContract.TargetLookup

namespace SQLean.CursorContract.DependencyLookup
open Advanced SelectContract Dependencies CopyContract.TargetLookup
open Lean (Json toJson)

private def input? (source : String) (fuel : Nat) {q : Advanced.Query}
    (top : Top f q) : Option (Missing source (Readable q)) := do
  return (← from? source fuel (underlying f)).lift (fun _ h =>
    original (Dependencies.source top h))

def query? (source : String) : Nat → (q : Advanced.Query) → Option (Missing source (Readable q))
  | fuel+1, ⟨.select s,[],false,_,_,_,_,_⟩ => do
    if h : physical s.source then input? source fuel (.select rfl h) else none
  | fuel+1, ⟨.fetchWithTies ⟨.select s,[],false,_,_,_,_,_⟩,[],false,[],none,none,[],false⟩ => do
    if h : physical s.source then input? source fuel (.ties rfl h) else none
  | fuel+1, ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ => do
    if let some left := query? source fuel l then
      return left.lift (fun _ h => (branches h).1)
    return (← query? source fuel r).lift (fun _ h => (branches h).2)
  | _, _ => none

structure Refutation (source : String) (d : CursorDeclaration) where
  miss : Missing source (Readable d.query)
  direct : ∀ p ps s after out, ¬ Transition p miss.lookup.tables ps s (.declare d) after out
  projected : ∀ p ts ps s after out, Covers miss.lookup.tables ts miss.schema →
    ¬ Transition p ts ps s (.declare d) after out

theorem noTransition {source : String} {d : CursorDeclaration} (miss : Missing source (Readable d.query))
    (covered : Covers miss.lookup.tables ts miss.schema) :
    ¬ Transition p ts ps s (.declare d) after out := by
  intro step
  exact noBinding miss.lookup covered (miss.requires ts (required step))

def exclude? (source : String) (d : CursorDeclaration) (fuel : Nat) :
    Option (Refutation source d) := do
  let miss ← query? source fuel d.query
  return ⟨miss,fun _ _ _ _ _ => noTransition miss (fun t mem _ => .inr ⟨t,mem,.inl rfl⟩),
    fun _ _ _ _ _ _ covered => noTransition miss covered⟩

def conditions := [
  "The supplied tables, named key indexes and stock names cover all possible relations on the effective search path or in the requested schema, including temporary tables, views and foreign tables.",
  "Stable PostgreSQL 16.15 name resolution without hooks. Every cursor session needs a valid query. Transaction state, schema access or another query error can determine the first SQLSTATE."]

def Refutation.json {source d} (r : Refutation source d) : Json :=
  Json.mkObj [("kind",toJson "cursor-transition"), ("command",toJson "declare"),
    ("unusedName",toJson d.name), ("needsActiveTransaction",toJson (!held d)),
    ("stage",toJson "catalog-check"), ("status",toJson "invalid"), ("resolution",toJson "closed-relations"),
    ("missingRelation",toJson (r.miss.schema.toList ++ [r.miss.name])),
    ("excluded",toJson "cursor.missing_relation"), ("obligations",Json.arr #[]), ("conditions",toJson conditions)]

end SQLean.CursorContract.DependencyLookup
