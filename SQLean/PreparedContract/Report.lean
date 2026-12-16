import SQLean.PreparedContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Lean.Data.Json

namespace SQLean.PreparedContract
open Advanced SelectContract
open Lean (Json toJson)

private def entryJson (column : OutputColumn → Json) (source : String) (entry : Entry) : Json :=
  Json.mkObj [("sql", toJson source), ("parameterTypes", toJson (entry.definition.types.map DataType.toSql)),
    ("outputColumns", toJson (entry.output.map column)),
    ("outputCollations", toJson (entry.output.map (fun c => c.collation.map CollationId.label)))]

structure Snapshot where
  registry : Registry := []
  sources : List (Name × String) := []
  deriving Inhabited

private def badSnapshot (msg : String) := invalid "prepared_registry" msg

/-- The first explicit cast fixes the next and only missing parameter.
Further casts of that same int4 parameter in later targets are ordinary
explicit coercions. The extended declaration is checked as a whole. -/
def inferNext? (d : PreparedQuery) : Option DataType := do
  guard (d.writtenTypes.isEmpty && d.types.length < 65535)
  let .query ⟨.select ⟨(.expression (.cast (.parameter (.numbered n)) t) _ :: rest),none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := d.body | none
  guard (n == d.types.length + 1 && t.modifiers.isEmpty &&
    [.int,.bigInt,.bool,.text].contains t.name)
  guard (rest.isEmpty || (t.name == .int && rest.all (fun
    | .expression (.cast (.parameter (.numbered i)) ⟨ty,[]⟩) _ =>
      i == n && [TypeName.int,.text].contains ty
    | _ => false)))
  return t

/-- A single explicit cast at a later slot leaves the intervening
positions without any evidence for a type. This is the 42P18 check
after successful type resolution of the referenced position. -/
structure Gap (d : PreparedQuery) where
  used : Nat
  type : DataType
  alias : Option Name
  plain : d.types = [] ∧ d.writtenTypes = []
  validName : nameSupported d.name = true
  skipped : 1 < used ∧ used ≤ 128
  supported : type = ⟨.int,[]⟩
  shape : d.body = .query {body := .select {items :=
    [.expression (.cast (.parameter (.numbered used)) type) alias]}}

def gap? (d : PreparedQuery) : Option (Gap d) := do
  if plain : d.types = [] ∧ d.writtenTypes = [] then
    if valid : nameSupported d.name = true then
      match shape : d.body with
      | .query ⟨.select ⟨[.expression (.cast (.parameter (.numbered n)) ⟨.int,[]⟩) a],
          none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
        if skipped : 1 < n ∧ n ≤ 128 then return ⟨n,_,a,plain,valid,skipped,rfl,shape⟩
        none
      | _ => none
  none

def extend (d : PreparedQuery) (t : DataType) := {d with types := d.types ++ [t]}

structure Inferred (p : Profile) (catalog : Catalog) (d : PreparedQuery) where
  type : DataType
  position : inferNext? d = some type
  checked : Certificate p catalog [] (.prepare (extend d type))

def infer? (p : Profile) (catalog : Catalog) (d : PreparedQuery) (fuel : Nat) :
    Option (Inferred p catalog d) := do
  match eq : inferNext? d with
  | none => none
  | some t => return ⟨t,eq,← (check p catalog [] (.prepare (extend d t)) fuel).toOption⟩

/-- Session elaboration retains the original command as the index. In
particular, a saved trailing OID has to follow from the written cast. -/
inductive Elaboration : PreparedCommand → PreparedCommand → Prop where
  | written : Elaboration cmd cmd
  | inferred (position : inferNext? d = some t) :
      Elaboration (.prepare d) (.prepare (extend d t))

structure SessionCertificate (p : Profile) (catalog : Catalog) (before : Registry)
    (cmd : PreparedCommand) where
  resolved : PreparedCommand
  elaboration : Elaboration cmd resolved
  checked : Certificate p catalog before resolved

def checkSession (p : Profile) (catalog : Catalog) (before : Registry)
    (cmd : PreparedCommand) (inferInputs : Bool) (fuel : Nat) :
    Except Failure (SessionCertificate p catalog before cmd) := do
  if fuel = 0 then throw exhausted
  match form : cmd with
  | .prepare d =>
    if inferInputs then
      match position : inferNext? d with
      | some t =>
        let cert ← check p catalog before (.prepare (extend d t)) fuel
        return ⟨_,form.symm ▸ Elaboration.inferred position,cert⟩
      | none =>
        if (gap? d).isSome then
          let _ ← checkEnvironment p catalog []
          -- Validate supplied entries and their uniqueness before relying on them.
          let _ ← checkRegistry p catalog before fuel
          throw (invalid "postgresql.42P18" "Could not determine data type of skipped parameter")
  | _ => pure ()
  return ⟨cmd,.written,← check p catalog before cmd fuel⟩

/-- Keep the exact SQL that created each entry. Re-parse it and verify its
parameter types and result descriptor before trusting any serialized metadata. -/
def decode (profile : Profile) (catalog : Catalog) (source : String) (fuel : Nat)
    (column : OutputColumn → Json) : Except Failure Snapshot := do
  let doc ← (Json.parse source).mapError badSnapshot
  let obj ← doc.getObj?.mapError badSnapshot
  unless obj.size == 1 do throw (badSnapshot "Expected an object with a statements array")
  let entries ← ((doc.getObjVal? "statements").bind Json.getArr?).mapError badSnapshot
  if entries.size > fuel then throw exhausted
  let mut reg := #[]
  let mut sources := #[]
  for item in entries do
    let sql ← ((item.getObjVal? "sql").bind Json.getStr?).mapError badSnapshot
    let .prepared (.prepare d) ← (Advanced.parse sql).mapError (badSnapshot ∘ toString)
      | throw (badSnapshot "Registry SQL must be a PREPARE definition")
    -- Reproduce any implicit trailing input from the saved SQL alone.
    -- Both the derived types and descriptor must match the saved entry.
    let d := match inferNext? d with
      | some t => extend d t
      | none => d
    let out ← checkDefinition profile catalog d fuel
    let entry : Entry := ⟨d, out.val⟩
    unless item == entryJson column sql entry do
      throw (badSnapshot s!"Saved parameter signature or result descriptor differs for '{d.name}'")
    reg := reg.push entry
    sources := sources.push (d.name, sql)
  return ⟨reg.toList, sources.toList⟩

def encode (reg : Registry) (sources : List (Name × String)) (column : OutputColumn → Json) :
    Except Failure Json := do
  let entries ← reg.mapM fun e => do
    let some (_, sql) := sources.find? (fun p => p.1 == e.definition.name)
      | throw (badSnapshot s!"Missing source for '{e.definition.name}'")
    pure (entryJson column sql e)
  return Json.mkObj [("statements", toJson entries)]

end SQLean.PreparedContract
