import SQLean.TextSearchContract.Spec
import SQLean.ObjectPrerequisites

namespace SQLean.TextSearchContract
open Advanced
open Lean (Json toJson)

/-- The parser supplies the token inventory, including for a guarded
DROP. Names of dictionaries in a replacement are resolved even when
there is no current mapping to modify. -/
def prerequisites (s : State) : TextSearchEdit → Prop
  | .dictionary target changes =>
    ∃ d ∈ s.dictionaries, resolve s (s.dictionaries.map Dictionary.id) target = .ok d.id ∧
      d.owned = true ∧ ∃ opts, changeOptions s d changes = .ok opts ∧
        legal {s with dictionaries := s.dictionaries.map fun x =>
          if x.id == d.id then {d with options := opts} else x} = true
  | .configuration target edit =>
    ∃ c ∈ s.configurations, resolve s (s.configurations.map Configuration.id) target = .ok c.id ∧
      c.owned = true ∧ ∃ ms, changeMapping s c edit = .ok ms ∧
        legal {s with configurations := s.configurations.map fun x =>
          if x.id == c.id then {c with mappings := ms} else x} = true

theorem requirements_iff :
    (legal s = true ∧ prerequisites s cmd) ↔ Nonempty (Certificate (some s) cmd) := by
  constructor
  · rintro ⟨input,conditions⟩
    cases cmd with
    | dictionary target changes =>
      obtain ⟨d,mem,lookup,owned,opts,applied,output⟩ := conditions
      exact ⟨⟨s,_,rfl,input,.dictionary lookup mem owned applied,output⟩⟩
    | configuration target edit =>
      obtain ⟨c,mem,lookup,owned,ms,applied,output⟩ := conditions
      exact ⟨⟨s,_,rfl,input,.configuration lookup mem owned applied,output⟩⟩
  · rintro ⟨⟨before,after,eq,input,step,output⟩⟩
    cases eq
    refine ⟨input,?_⟩
    cases step with
    | dictionary lookup mem owned applied | configuration lookup mem owned applied =>
      exact ⟨_,mem,lookup,owned,_,applied,output⟩

structure Inspection (source : String) (cmd : TextSearchEdit) where
  context : ObjectPrerequisites.Compact source
  obligation : State → Prop
  exactFor : ∀ s, obligation s ↔ Nonempty (Certificate (some s) cmd)

def inspect? (source : String) (cmd : TextSearchEdit) : Option (Inspection source cmd) := do
  return ⟨← ObjectPrerequisites.compact? source,fun s => legal s = true ∧ prerequisites s cmd,
    fun _ => requirements_iff⟩

private def path (t : ConstraintRef) := t.database.toList ++ t.schema.toList ++ [t.name]

private def action : MappingEdit → String × List Name × List ConstraintRef × Bool
  | .assign overwrite ts ds => (if overwrite then "alter" else "add", ts, ds, false)
  | .replace ts a b => ("replace",ts,[a,b],false)
  | .drop guard ts => ("drop",ts,[],guard)

def Inspection.json (_r : Inspection source cmd) : Json :=
  let (target,kind,ts,ds,guard,keys) := match cmd with
    | .dictionary t changes => (t,"dictionary",[],[],false,changes.map Prod.fst)
    | .configuration t edit =>
      let (k,tokens,dicts,g) := action edit
      (t,k,tokens,dicts,g,[])
  Json.mkObj [("kind",toJson "text-search-prerequisites"), ("stage",toJson "catalog-check"),
    ("status",toJson "unsupported"), ("action",toJson kind), ("target",toJson (path target)),
    ("tokens",toJson ts.eraseDups), ("dictionaries",toJson (ds.map path)), ("ifExists",toJson guard),
    ("options",toJson keys), ("obligations",Lean.Json.arr #[Json.mkObj [
      ("field",toJson "textSearchState"), ("type",toJson "TextSearchContract.State")]])]

end SQLean.TextSearchContract
