import SQLean.SchemaPrerequisites
import SQLean.SchemaOuterChildren

/-! Some CREATE SCHEMA commands fail independently of role membership
or the namespace inventory. In particular the role and reserved-name
checks precede a possible IF NOT EXISTS skip. -/
namespace SQLean.SchemaExclusions
open Advanced SchemaElementContract
open Lean (Json toJson)

def authorization (c : CreateSchema) : Option SchemaRole :=
  match c.target with | .named _ auth => auth | .authorization auth => some auth

def knownName (c : CreateSchema) : Option Name :=
  match c.target with
  | .named n _ | .authorization (.named n) => some n
  | _ => none

private def impossibleRole : SchemaRole → Bool
  | .publicRole => true
  | .named n => SchemaContract.catalogName n && !SchemaContract.ordinaryRole n
  | _ => false

def invalidHeader (c : CreateSchema) :=
  (authorization c).any impossibleRole || (knownName c).any (·.startsWith "pg_")

private theorem eligible (cert : SchemaContract.Certificate env c) :
    SchemaContract.Eligible cert.before c cert.requestedOwner := by
  have valid := cert.valid
  generalize cert.created = created at valid
  generalize cert.after = after at valid
  cases valid with
  | created ok | skipped ok => exact ok

theorem named (cert : SchemaContract.Certificate env c) (name : knownName c = some n) :
    n = SchemaContract.schemaName c cert.requestedOwner := by
  have assigned := (eligible cert).authorization
  cases h : c.target with
  | named => simp [knownName,h] at name; simpa [SchemaContract.schemaName,h] using name.symm
  | authorization a =>
    cases a <;> simp [knownName,h] at name
    simp [SchemaContract.roleOf,h] at assigned
    simpa [SchemaContract.schemaName,h] using name.symm.trans assigned

theorem permitted (cert : SchemaContract.Certificate env c) : invalidHeader c = false := by
  have e := eligible cert
  have roleOK : SchemaContract.ordinaryRole cert.requestedOwner = true := by
    have inv := e.inventory
    simp only [SchemaContract.Context.wellFormed, Bool.and_eq_true] at inv
    exact List.all_eq_true.mp inv.1.1.1.1.1.1 _ e.roleExists
  have assigned := e.authorization
  have good : (authorization c).any impossibleRole = false := by
    cases h : authorization c with
    | none => rfl
    | some r =>
      change (match authorization c with
        | none | some .currentUser | some .currentRole => some cert.before.currentUser
        | some .sessionUser => some cert.before.sessionUser
        | some (.named n) => some n
        | some .publicRole => none) = some cert.requestedOwner at assigned
      rw [h] at assigned
      cases r <;> try rfl
      · simp only [Option.some.injEq] at assigned
        simp [impossibleRole,assigned,roleOK]
      · contradiction
  unfold invalidHeader
  cases h : knownName c with
  | none => simp [good]
  | some n => simp [good,named cert h,e.unreserved]

def mismatch (c : CreateSchema) (es : List SchemaElement) :=
  (knownName c).any fun n => SchemaContract.catalogName n && es.any fun e =>
    (namespaceOf e).any fun m => SchemaContract.catalogName m && m != n

private def alone : SchemaElement → Bool
  | .index _ | .indexDefinition _ | .trigger _ => true
  | .view d => d.persistence == .temporary
  | _ => false

def solitary : List SchemaElement → Bool
  | [e] => alone e
  | _ => false

/-- The first index has no relation in the newly installed schema. A
temporary view cannot be installed in this non-temporary namespace. -/
private theorem firstStep (unreserved : ns.startsWith "pg_" = false)
    (step : Step p (initial ns scope layout) child after) : alone child = false := by
  cases step with
  | table | sequence => rfl
  | index _ cert =>
    have edit := cert.valid
    generalize cert.created = created at edit
    generalize cert.requested = requested at edit
    generalize cert.afterTables = result at edit
    generalize cert.after = after at edit
    cases edit with
    | create d | skip d =>
      have target := d.target
      simp [initial] at target
  | writtenIndex _ cert =>
    have target := cert.target
    simp [initial] at target
  | @view d _ cert =>
    change (d.persistence == TablePersistence.temporary) = false
    cases temp : d.persistence <;> try rfl
    · have ordinary : ns ≠ "pg_temp" := by
        intro eq; subst ns
        exact (String.startsWith_string_eq_false_iff.mp unreserved) ⟨"temp".toList,rfl⟩
      have target := cert.found
      simp [ViewDefinitionContract.address,initial,temp,ordinary,pure,Except.pure,Bind.bind,Except.bind] at target
      have other : (ns == "pg_temp") = false := by simpa using ordinary
      rw [other] at target
      change Except.error (ViewDefinitionContract.Issue.sql "42P16") = .ok cert.id at target
      contradiction

private theorem singleton (cert : Certificate p env scope c es layout) : solitary es = false := by
  have steps := cert.children
  cases h : es with
  | nil => rfl
  | cons child rest =>
    cases rest with
    | cons => rfl
    | nil =>
      have ordered : scheduled es = [child] := by
        rw [h]
        cases child <;> rfl
      rw [ordered] at steps
      cases steps with
      | cons step _ => exact firstStep (eligible cert.header).unreserved step

inductive Reason where
  | header | namespace | standalone
  deriving Repr, BEq

def issue (c : CreateSchema) (es : List SchemaElement) : Option Reason :=
  if invalidHeader c then some .header
  else if mismatch c es then some .namespace
  else if solitary es then some .standalone
  else none

private theorem compatible (h : SchemaContract.Certificate env c)
    (names : es.all (fun e => (namespaceOf e).all (· == SchemaContract.schemaName c h.requestedOwner)) = true)
    (one : solitary es = false) : issue c es = none := by
  have ok : mismatch c es = false := by
    unfold mismatch
    cases hn : knownName c with
    | none => rfl
    | some n =>
      rw [named h hn]
      simp only [Option.any_some,(eligible h).representable,Bool.true_and,List.any_eq_false]
      intro e mem
      have same := List.all_eq_true.mp names e mem
      cases ns : namespaceOf e <;> simp [ns] at same ⊢
      simp [same]
  simp [issue,permitted h,ok,one]

theorem noElements (bad : issue c es = some reason) :
    ¬ Nonempty (Certificate p env scope c es layout) := by
  rintro ⟨cert⟩
  rw [compatible cert.header cert.names (singleton cert)] at bad
  contradiction

theorem noOuter (bad : issue c es = some reason) :
    ¬ Nonempty (SchemaOuterChildren.Certificate p source env c es) := by
  rintro ⟨cert⟩
  have step := cert.step
  generalize cert.after = after at step
  cases step with
  | grant =>
    rw [compatible cert.header (by simp [namespaceOf]) rfl] at bad
    contradiction
  | @table t _ _ _ simple _ =>
    simp [SchemaOuterChildren.tableChild] at simple
    rw [compatible cert.header (by simp [namespaceOf,simple]) rfl] at bad
    contradiction

theorem noHeader (bad : issue c [] = some reason) :
    ¬ Nonempty (SchemaContract.Certificate env c) := by
  rintro ⟨cert⟩
  rw [compatible cert rfl rfl] at bad
  contradiction

def Reason.code : Reason → String
  | .header => "schema.identity"
  | .namespace => "schema.child_namespace"
  | .standalone => "schema.child_target"

def Reason.message : Reason → String
  | .header => "The requested namespace or authorization cannot be used for CREATE SCHEMA"
  | .namespace => "A child belongs to a different schema"
  | .standalone => "This child cannot be installed by itself in the new schema"

def conditions := SchemaPrerequisites.conditions ++ [
  "Ordinary roles and system table modifications disabled. A guarded schema checks role eligibility and reserved names before skipping an occupied namespace."]

def Reason.json (reason : Reason) (r : SchemaPrerequisites.Report source c es) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "schema-refutation"),
    ("conditions",toJson conditions),("obstruction",toJson reason.code),("obligations",Json.arr #[])]
  fields.foldl (fun j pair => j.setObjVal! pair.1 pair.2) r.json

end SQLean.SchemaExclusions
