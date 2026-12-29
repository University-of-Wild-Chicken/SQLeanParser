import SQLean.WrittenDomainContract.Checker
import SQLean.WrittenDomainContract.Json
import SQLean.InitialCatalog.Definitions
import SQLean.IndexContract.Lookup

/-! A conditional domain environment. ALTER is evaluated against a
certified creation, including the array, privilege and value inventories.
The compact table input on its own does not assert these conditions. -/
namespace SQLean.WrittenDomainContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, bootstrap role sqlean_test, implicit pg_catalog then public, standard strings, pinned UTF8 collations, stock routines and operators. No event triggers or competing user objects.",
  "The reported target schema exists with CREATE and USAGE. pg_temp denotes the private temporary namespace. CREATE starts with no application types, functions or sequences.",
  "For ALTER the indicated domain was created over pg_catalog.int4, without constraints, defaults, dependent objects or stored values. Each command uses its own snapshot."]

def command : Advanced.Statement → Option WrittenDomain
  | .typeDefinition c => ofTypeDefinition c
  | .writtenDomain c => some c
  | _ => none

def seed (c : WrittenDomain) : WrittenDomain :=
  ⟨c.path,.create (.named ⟨⟨.int,[]⟩,false,false,[]⟩) []⟩

private def projectionName : WrittenDomainEdit → List Name
  | .add (.rule ⟨_,.check (.binary _ (.fieldSelect (.column none "value" none) n) _),_⟩) =>
    if TableNamespace.idOK n && !InitialCatalog.routineNames.contains n then [n] else []
  | _ => []

def targetSchema (c : WrittenDomain) : Name :=
  match c.path with | [ns,_] => ns | _ => "public"

def creating (c : WrittenDomain) := c.edit matches .create ..

def environment (c : WrittenDomain) : Option State := do
  let ns := targetSchema c
  guard (ns == "public" || ns == "pg_temp" ||
    (TableNamespace.idOK ns && !ns.startsWith "pg_" && InitialCatalog.unknownSchema ns))
  let s ← InitialCatalog.Definitions.domainState (if creating c then c else seed c)
  let schema := if s.schemas.contains ns then [] else [ns]
  return {s with schemas := s.schemas ++ schema, usableSchemas := s.usableSchemas ++ schema
                 createSchemas := s.createSchemas ++ schema
                 closedRoutines := (s.closedRoutines ++ projectionName c.edit).eraseDups}

/-- The existence assumption for ALTER is witnessed by a full transition.
It is not a guessed entry bypassing the domain or implicit array checks. -/
inductive Prepared (c : WrittenDomain) (s : State) : State → Type where
  | vacant (create : creating c = true) : Prepared c s s
  | installed (alter : creating c = false) (cert : Certificate s (seed c)) : Prepared c s cert.after

inductive Outcome (c : WrittenDomain) (s : State) where
  | applied (cert : Certificate s c) (row : Entry) (only : cert.after.domains = [row])
      (array : cert.after.types.any (fun t => t.id == row.id && t.array == some (TypeDefinitionContract.arrayId row.id)) = true)
  | rejected (code : String) (failed : evaluate s c = .error (.rejected code))
  | lookup (code : String) (pending : ∃ why, evaluate s c = .error (.uncovered why))
      (unbound : InitialCatalog.Definitions.domainLookup c = some (.error code))

theorem unique {s c} (left right : Certificate s c) : left.after = right.after :=
  Except.ok.inj (left.valid.2.1.symm.trans right.valid.2.1)

theorem lookup_excludes {c : WrittenDomain} {s : State}
    (pending : ∃ why, evaluate s c = .error (.uncovered why)) :
    ¬ ∃ after, Transition s c after := by
  rintro ⟨_,_,h,_⟩
  obtain ⟨_,e⟩ := pending
  rw [e] at h
  cases h

private def decide? (c : WrittenDomain) (s : State) : Option (Outcome c s) := do
  guard (legal s)
  match h : evaluate s c with
  | .error (.rejected code) => return .rejected code h
  | .error (.uncovered why) =>
    match lookup : InitialCatalog.Definitions.domainLookup c with
    | some (.error code) => return .lookup code ⟨why,h⟩ lookup
    | _ => none
  | .ok after =>
    if ok : legal s = true ∧ legal after = true then
      match only : after.domains with
      | [row] =>
        if linked : after.types.any (fun t => t.id == row.id && t.array == some (TypeDefinitionContract.arrayId row.id)) then
          return .applied ⟨after,ok.1,h,ok.2⟩ row only linked
        none
      | _ => none
    else none

structure Report (source : String) (stmt : Advanced.Statement) where
  compact : IndexContract.Lookup.compact source = true
  empty : decodeCatalogJson source = .ok []
  cmd : WrittenDomain
  decoded : command stmt = some cmd
  start : State
  projected : environment cmd = some start
  before : State
  setup : Prepared cmd start before
  outcome : Outcome cmd before

def check? (source : String) (stmt : Advanced.Statement) : Option (Report source stmt) := do
  if compact : IndexContract.Lookup.compact source then
    match empty : decodeCatalogJson source with
    | .ok [] =>
      match decoded : command stmt with
      | some cmd =>
        match projected : environment cmd with
        | some start =>
          if create : creating cmd then
            return ⟨compact,empty,cmd,decoded,start,projected,start,.vacant create,← decide? cmd start⟩
          else
            let .ok cert := check start (seed cmd) | none
            return ⟨compact,empty,cmd,decoded,start,projected,cert.after,.installed (by simpa using create) cert,
                    ← decide? cmd cert.after⟩
        | none => none
      | none => none
    | _ => none
  else none

def Report.issue (r : Report source stmt) : Option String :=
  match r.outcome with
  | .applied .. => none
  | .rejected code _ | .lookup code .. => some code

def Report.json (r : Report source stmt) : Json :=
  let after := match r.outcome with | .applied cert .. => cert.after | _ => r.before
  let rows := fun (s : State) => Json.mkObj [
    ("domains",toJson s.domains),("types",toJson (s.types.filter (·.id.schema != "pg_catalog")))]
  Json.mkObj [("schema",toJson (targetSchema r.cmd)),("before",rows r.before),("after",rows after),
    ("closedRoutines",toJson r.before.closedRoutines),("sqlstate",toJson r.issue)]

end SQLean.WrittenDomainContract.Transitions
