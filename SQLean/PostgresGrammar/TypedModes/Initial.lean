import SQLean.PostgresGrammar.TypedModes.Spec
import SQLean.InitialCatalog.Types

/-! Type lookup in the fresh postgres database, with the stock search
path and no session-local objects. The raw TypeName entry admits SETOF
and pseudo-types. Contexts such as table columns impose further restrictions. -/
namespace SQLean.PostgresGrammar.TypedModes.Initial
open Advanced

inductive Result where
  | rejected (state : String)
  | found (oid : Nat) (setOf : Bool)

def nameOK (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 63 && !s.toList.contains (Char.ofNat 0)

def kind? : Name → Option Nat
  | "xml" => some 142
  | "unknown" => some 705
  | "trigger" => some 2279
  | _ => none

def named (t : ObjectTypeName) (qualifiers : List Name) (mods : List Advanced.Expr) :
    Option Result := do
  let .named ns n := t.base.name | none
  guard (nameOK n && ns.all nameOK && qualifiers.all nameOK)
  if let [db] := qualifiers then
    guard ns.isSome
    if db != "postgres" then return .rejected "0A000"
  else if !qualifiers.isEmpty then
    guard ns.isSome
    return .rejected "42601"
  match InitialCatalog.hasType? ns n with
  | none =>
    let some schema := ns | none
    guard (schema != "pg_temp" && !schema.startsWith "pg_temp_" && !schema.startsWith "pg_toast_temp_")
    return .rejected "3F000"
  | some false => return .rejected "42704"
  | some true =>
    guard (ns.getD "pg_catalog" == "pg_catalog" && mods.isEmpty &&
      t.base.modifiers.isEmpty && t.bounds.isEmpty && !t.arrayKeyword)
    return .found (← kind? n) t.setOf

inductive Lookup : RoutineTargetType → Result → Prop where
  | plain (matchesName : named t [] [] = some out) : Lookup (.named t) out
  | modified (matchesName : named t ns mods = some out) : Lookup (.modified t mods ns) out
  | badArg (typ : [TypeName.bit,.varbit,.numeric].contains t.base.name = true)
      (arg : (mods.head? matches some .setToDefault) = true) : Lookup (.modified t mods []) (.rejected "42601")

def decide? : (t : RoutineTargetType) → Option {out // Lookup t out}
  | .named t => do
    let c ← (named t [] []).attach
    return ⟨_,.plain c.property⟩
  | .modified t mods ns => do
    if let some c := (named t ns mods).attach then return ⟨_,.modified c.property⟩
    if h : ns = [] then
      if typ : [TypeName.bit,.varbit,.numeric].contains t.base.name = true then
        if arg : (mods.head? matches some .setToDefault) = true then return ⟨_,h.symm ▸ Lookup.badArg typ arg⟩
    none
  | _ => none

end SQLean.PostgresGrammar.TypedModes.Initial
