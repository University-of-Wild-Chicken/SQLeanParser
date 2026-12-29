import SQLean.AlterObjectContract.Json
import SQLean.AdvancedPretty

namespace SQLean.AlterObjectContract.Prerequisites
open Advanced
open Lean (Json toJson)

/-- No relocation or auto-extension change reallocates an address. This
includes the companion row type, array, indexes and owned objects. -/
theorem preserved {before cmd after} (step : Transition before cmd after) :
    after.objects.map Object.key = before.objects.map Object.key := by
  cases step with
  | skip => rfl
  | move =>
    simp only [relocated,List.map_map]
    apply List.map_congr_left
    intro o _
    simp only [Function.comp_apply]
    split <;> rfl
  | dependency => rfl

theorem uniqueOrSkipped {before cmd after} (step : Transition before cmd after) :
    (∃ o, visibleCandidates before cmd.target = [o] ∧ rightKind cmd.target o = true) ∨
    (skipOK cmd = true ∧ visibleCandidates before cmd.target = [] ∧ after = before) := by
  cases step with
  | skip permitted absent => exact .inr ⟨permitted,absent,rfl⟩
  | move _ lookup kind | dependency _ lookup kind => exact .inl ⟨_,lookup,kind⟩

theorem extensionRequired {before cmd after remove name}
    (step : Transition before cmd after) (edit : cmd.action = .extensionDependency remove name) :
    name ∈ before.extensions ∧ after.objects = before.objects := by
  cases step with
  | skip permitted => simp [skipOK,edit] at permitted
  | move moved => rw [edit] at moved; contradiction
  | dependency dep _ _ _ installed =>
    rw [edit] at dep
    cases dep
    exact ⟨installed,rfl⟩

theorem relocationPreservesEdges {before cmd after ns}
    (step : Transition before cmd after) (edit : cmd.action = .setSchema ns) :
    after.dependencies = before.dependencies := by
  cases step with
  | skip | move => rfl
  | dependency dep => rw [edit] at dep; contradiction

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

private def target : AlterIdentity → List (String × Json) × List String
  | .routine kind f =>
    let k := match kind with | .function => "function" | .procedure => "procedure" | .routine => "routine"
    ([("targetKind",toJson k),("name",toJson f.name),("inputTypes",toJson (f.arguments.map (·.map DataType.toSql)))],
     [if f.arguments.isSome then "exact-input-identity" else "unique-visible-kind"])
  | .trigger name t =>
    ([("targetKind","trigger"),("name",toJson name),("relation",toJson t.name)],["parent-relation","trigger-on-parent"])
  | .relation kind t guarded =>
    let k := match kind with
      | .table => "table" | .view => "view" | .index => "index" | .materializedView => "materializedView"
      | .foreignTable => "foreignTable" | .sequence => "sequence" | _ => kind.sql
    ([("targetKind",toJson k),("name",toJson t.name),("ifExists",toJson guarded)],
     ["visible-relation","relation-kind"] ++ (if kind == .sequence then ["unowned-sequence"] else []))

def report (cmd : AlterObject) : Json :=
  let (fields,lookup) := target cmd.target
  let (edit,requirements) : List (String × Json) × List String := match cmd.action with
    | .setSchema ns => ([("operation","setSchema"),("destination",toJson ns)],
      ["destination-schema","schema-create","companion-addresses","destination-name-collisions"])
    | .extensionDependency remove ext =>
      ([("operation","extensionDependency"),("remove",toJson remove),("extensionName",toJson ext)],
       ["installed-extension","auto-extension-edges"])
  let obligations := ["alterObjectState","effective-search-path","object-ownership"] ++ lookup ++ requirements
  Json.mkObj ([("kind",toJson "alter-object-prerequisites"),("database",toJson (databaseOf cmd.target)),
    ("schema",toJson (namespaceOf cmd.target)),("skipIfAbsent",toJson (skipOK cmd)),
    ("obligations",toJson obligations),("conditions",toJson [
      "The supplied object inventory includes visible identities and effective privileges. IF EXISTS on a missing relation skips destination checks.",
      "Schema moves preserve object addresses and dependency edges. Extension changes preserve all objects and require an installed extension."])] ++ fields ++ edit)

end SQLean.AlterObjectContract.Prerequisites
