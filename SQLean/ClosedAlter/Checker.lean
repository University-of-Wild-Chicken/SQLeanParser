import SQLean.ClosedAlter.Spec
import SQLean.RelationAlterContract.RequirementJson
import SQLean.RelationSettingsContract.Checker
import SQLean.IndexContract.Lookup
import SQLean.InitialCatalog.Relations

namespace SQLean.ClosedAlter
open Advanced SelectContract
open Lean (Json toJson)

def conditions := [
  "The command runs at top level in autocommit mode. Transaction restrictions can precede target lookup.",
  "The supplied standalone tables, their named key indexes and stock relations cover every possible target on the effective search path or in the requested schema. No unlisted temporary object, view, foreign table, sequence or other relation can supply the name.",
  "Name resolution is stable and no hook intervenes. A failed prerequisite rules out a successor without choosing the first PostgreSQL error. An unqualified IF EXISTS skips an absent target before any edits."]

structure Lookup (source : String) (n : Name) where
  tables : Catalog
  compact : IndexContract.Lookup.compact source = true
  decoded : (Advanced.decodeCatalogJson source).toOption = some tables
  environment : EnvironmentEvidence .basicV37 tables []
  isolated : DDLContract.isolatedTables tables = true
  absent : Absent tables InitialCatalog.relationNames n

def lookup? (source : String) (ns : Option Name) (n : Name) : Option (Lookup source n) := do
  guard (DDLContract.exactName n && !n.startsWith "pg_" &&
    ns.all (fun k => DDLContract.exactName k && !k.startsWith "pg_" && k != "information_schema"))
  if compact : IndexContract.Lookup.compact source then
    let ⟨ts,decoded⟩ ← (Advanced.decodeCatalogJson source).toOption.attach
    let .ok env := checkEnvironment .basicV37 ts [] | none
    if ok : DDLContract.isolatedTables ts ∧ n ∉ InitialCatalog.relationNames ∧
        DDLContract.namespaceAvailable ts n then
      return ⟨ts,compact,decoded,env.down,ok.1,ok.2.1,ok.2.2⟩
    none
  else none

structure Result (source : String) (cmd : Advanced.Statement) where
  name : Name
  lookup : Lookup source name
  skipped : Bool
  proof : match cmd with
    | .relationAlteration c =>
      ∃ (ns : Option Name), ∃ inh steps,
        c.target = .relation skipped inh ⟨ns.toList ++ [name],[]⟩ steps ∧
        ∀ s, Actions.CoversTarget lookup.tables InitialCatalog.relationNames s ns →
        if skipped then RelationAlterContract.legal s = true → name ∈ s.closedNames →
          RelationAlterContract.Transition s c s
        else ¬ Nonempty (RelationAlterContract.Certificate s c)
    | .relationSettings c =>
      c.relation.name = name ∧ c.ifExists = skipped ∧
      ∀ s, Settings.CoversTarget lookup.tables InitialCatalog.relationNames s c.relation.schema →
        if skipped then name ∈ s.closedNames → RelationSettingsContract.change s c = .ok s
        else ¬ Nonempty (RelationSettingsContract.Certificate (some s) c)
    | _ => False

open RelationAlterContract in
def actions? (source : String) (cmd : RelationAlteration) :
    Option (Result source (.relationAlteration cmd)) := do
  let ⟨ok⟩ ← Prerequisites.evidence cmd
  if raw : ConstraintActions.relation cmd = none then
    match h : cmd.target with
    | .relation false inh ⟨[n],[]⟩ steps =>
      let l ← lookup? source none n
      return ⟨n,l,false,by
        exact ⟨none,inh,steps,h,fun _ complete => Actions.excludes l.absent complete h raw⟩⟩
    | .relation false inh ⟨[k,n],[]⟩ steps =>
      let l ← lookup? source (some k) n
      return ⟨n,l,false,by
        exact ⟨some k,inh,steps,h,fun _ complete => Actions.excludes l.absent complete h raw⟩⟩
    | .relation true inh ⟨[n],[]⟩ steps =>
      let l ← lookup? source none n
      return ⟨n,l,true,by
        exact ⟨none,inh,steps,h,fun _ complete => Actions.skip l.absent complete h raw ok⟩⟩
    | _ => none
  else none

open RelationSettingsContract in
def settings? (source : String) (cmd : AlterRelationSettings) :
    Option (Result source (.relationSettings cmd)) := do
  guard (!impossible cmd)
  if well : cmd.relation.database = none ∧ cmd.settings.isEmpty = false ∧ invalidOrdinal cmd = false then
    let l ← lookup? source cmd.relation.schema cmd.relation.name
    if g : cmd.ifExists then
      if plain : cmd.relation.schema = none then
        return ⟨cmd.relation.name,l,true,by
          exact ⟨rfl,g,fun _ complete closed =>
            Settings.skip l.absent complete g plain well.1 closed well.2.1 well.2.2⟩⟩
      none
    else
      return ⟨cmd.relation.name,l,false,by
        exact ⟨rfl,Bool.eq_false_iff.mpr g,fun _ complete =>
          Settings.excludes l.absent complete (Bool.eq_false_iff.mpr g)⟩⟩
  else none

/-- The two derivations are parametric in the target kind. Keep the
existing ALTER TABLE report and label other pg_class targets separately. -/
def tableCommand : Advanced.Statement → Bool
  | .relationAlteration c => c.kind == .table
  | .relationSettings c => c.kind == .table
  | _ => false

def Result.json (r : Result source cmd) (requirements : Json) : Json :=
  let table := tableCommand cmd
  let fields : List (String × Json) := [
    ("resolution",toJson (if table then "closed-tables" else "closed-relations")),
    ("obligations",Json.arr #[]),("status",toJson (if r.skipped then "valid" else "invalid")),
    ("conditions",toJson conditions),((if table then "missingTable" else "missingRelation"),toJson r.name)]
  fields.foldl (fun o f => o.setObjVal! f.1 f.2) requirements

end SQLean.ClosedAlter
