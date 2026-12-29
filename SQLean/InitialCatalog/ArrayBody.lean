import SQLean.RoutineContract.InitialFamilyRegistration
import SQLean.RoutineContract.InformationSQL

/-! A quoted SQL range query over an anyarray argument can have a
well-typed body before a particular caller has been chosen. Require both
symbolic positional inference and a complete set of concrete derivations.
Keep the proof of registration separate for callers supplying a table list. -/
namespace SQLean.InitialCatalog.ArrayBody
open Advanced RoutineContract PostgresScript SelectContract
open Lean (Json toJson)

private def admitted (p : PolymorphicFamily.Partition r) :=
  p.decisions.outcomes.map fun (v,i) => (v.types,v.expected,i.isNone)

private def requested : List (List ScalarType × Option (List OutputColumn) × Bool) :=
  InformationSQL.domain.map fun (_,t) => ([.array t],none,true)

structure Body (source : String) (stmt : Advanced.Statement) where
  routine : Routine
  linked : (stmt == .routine routine) = true
  raw : DeferredBody source routine
  inferred : polyResultDeducible routine = true
  family : InformationSQL.Family routine
  array : family.certificate.signature.inputs = [.arr]
  projection : family.certificate.signature.results = [.elem,.int4]
  partition : PolymorphicFamily.Partition routine
  complete : admitted partition = requested

variable {source : String} {stmt : Advanced.Statement}

/-- The range source, ordinal expression and indexed output were typed
from this declaration's actual query, independently of its OUT labels. -/
theorem Body.query (b : Body source stmt) :
    ∃ q, b.routine.body = .quoted [.query q] ∧
      InformationSQL.arrayQuery? [.arr] q = some [.elem,.int4] := by
  have valid := b.family.certificate.valid
  generalize b.routine.body = body at valid
  cases valid with
  | direct mono _ _ | atomic mono _ _ => simp [b.family.symbolic] at mono
  | quoted _ typed => exact ⟨_,rfl,by simpa [b.array,b.projection] using typed⟩
  | text family _ => simp [InformationSQL.Signature.textFamily,b.projection] at family

/-- A domain member binds the same element in the OUT signature as in
the argument. Its body also has the ordinary concrete routine certificate,
with no caller-provided record descriptor. -/
theorem Body.specialization (b : Body source stmt) (v : String × ScalarType)
    (hv : v ∈ InformationSQL.domain) :
    InformationSQL.Bound b.routine b.family.certificate.signature v.2 ∧
    RoutineContract.Certificate .basicV37 [] b.routine
      (PolymorphicFamily.Invocation.caller ⟨[.array v.2],none⟩) := by
  refine ⟨b.family.resolved v hv, ?_⟩
  have mem : ([ScalarType.array v.2],none,true) ∈ admitted b.partition := by
    rw [b.complete]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨⟨⟨ts,rec?⟩,issue⟩,good,eq⟩ := List.mem_map.mp mem
  change (ts,rec?,issue.isNone) = ([.array v.2],none,true) at eq
  cases issue with
  | some _ => simp at eq
  | none =>
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact b.partition.admitted good

def body? (source : String) (stmt : Advanced.Statement) : Option (Body source stmt) := do
  match parsed : Advanced.parse source with
  | .ok (.routine r) =>
    let family ← InformationSQL.family? r
    if shape : family.certificate.signature.inputs = [.arr] ∧
        family.certificate.signature.results = [.elem,.int4] then
      if linked : stmt == .routine r then
        if inferred : polyResultDeducible r then
          let raw ← checkDeferredBody source r parsed
          let partition ← PolymorphicFamily.partition? r
          if complete : admitted partition = requested then
            return ⟨r,linked,raw,inferred,family,shape.1,shape.2,partition,complete⟩
    none
  | _ => none

def Body.conditions (_ : Body source stmt) : List String := [
  "Select this registered public SQL overload in PostgreSQL 16.15 with stock pg_catalog operators, functions, types and collations. No intervening schema changes or hooks.",
  "Body typing covers exactly the listed array arguments with their own element type and an integer OUT field. A particular caller, values, bounds, arithmetic overflow and execution remain external."]

def Body.field (b : Body source stmt) : String × Json :=
  ("arrayRangeBody", Json.mkObj [
    ("outputs",toJson b.family.certificate.signature.fields),
    ("specializations",toJson (InformationSQL.domain.map fun (name,_) =>
      Json.mkObj [("argument",toJson (name ++ "[]")),("results",toJson [name,"integer"])])),
    ("rangeSource","pg_catalog.generate_series(integer,integer,integer)"),
    ("setReturning",true)])

private def state? (d : RoutineDeclaration) :=
  (polymorphicCreation? d).orElse fun _ => InformationSQL.inventory? d initialRoutineState

/-- The initial profile also validates the header and AS text against
the very row returned by the ordinary SQL registration path. -/
structure Certificate (source : String) (stmt : Advanced.Statement) where
  body : Body source stmt
  definition : RoutineDeclaration
  header : Advanced.quotedRoutineHeader? source = some definition
  aligned : InitialFamilyRegistration.agrees body.routine definition = true
  state : LanguageRoutineContract.State
  initial : state? definition = some state
  row : LanguageRoutineContract.ProcRow
  selected : registeredRow? source (InitialFamilyRegistration.context state) 1024 = some (.ok row)
  stored : row.source = body.raw.text
  publicSchema : row.schema = "public"
  named : row.name = body.routine.name
  argument : row.args = [2277]
  result : row.result = 2249 ∧ row.setResult = true
  layout : row.parameterLayout = some ⟨[2277,2283,23],["i","o","o"],0⟩

def certify? (source : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  let b ← body? source stmt
  match header : Advanced.quotedRoutineHeader? source with
  | none => none
  | some d =>
    if aligned : InitialFamilyRegistration.agrees b.routine d then
      match initial : state? d with
      | none => none
      | some state =>
        match selected : registeredRow? source (InitialFamilyRegistration.context state) 1024 with
        | some (.ok row) =>
          if h : row.source = b.raw.text ∧ row.schema = "public" ∧ row.name = b.routine.name ∧
              row.args = [2277] ∧ (row.result = 2249 ∧ row.setResult = true) ∧
              row.parameterLayout = some ⟨[2277,2283,23],["i","o","o"],0⟩ then
            return ⟨b,d,header,aligned,state,initial,row,selected,h.1,h.2.1,h.2.2.1,
              h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
          else none
        | _ => none
    else none

def Certificate.conditions (c : Certificate source stmt) : List String :=
  "The declaration is created in the empty public schema of a fresh PostgreSQL 16.15 database." ::
    c.body.conditions

def Certificate.fields? (c : Certificate source stmt) (pending : Json) :
    Option (List (String × Json)) := do
  let family ← PolymorphicFamily.report? c.body.routine (some c.body.partition)
  let contract ← InformationSQL.obligation? c.body.routine
  let caller := (pending.setObjVal! "staticContract" contract).setObjVal! "polymorphicFamily" family
  return [("stage","sql-body"),c.body.field,
    ("familyContext",c.body.partition.context c.row.schema),("invocationAssurance",caller)]

end SQLean.InitialCatalog.ArrayBody
