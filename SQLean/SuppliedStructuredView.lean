import SQLean.SuppliedCompositeCasts
import SQLean.SuppliedCompositeView

/-! A fresh public view whose SELECT casts table rows to registered
standalone composites. The structured catalog supplies the existing
type identities and layouts. Naming the new view allocates no OID here. -/
namespace SQLean.SuppliedStructuredView
open Advanced SelectContract
open SystemAttributeContract (Field)

def conditions := [
  "The supplied ordinary permanent public tables and the structured type snapshot describe one PostgreSQL 16.15 catalog. Live composite attributes appear in physical order. The effective search path is pg_catalog, public with creation in public.",
  "The relation and type inventories cover the destination and the type inventory covers its ordinary array name. The initial ordinary view list is empty. No temporary objects, competing casts, hooks or concurrent DDL alter resolution.",
  "Stored view attributes are nullable. The output records the new view name and descriptor. OID allocation, default ACLs, execution privileges and evaluation of the query are external."]

/-- Only the table projection goes through the ordinary view header.
The cast proof and the destination check retain the original snapshot. -/
private def tableInput? (schema : String) : Option String := do
  let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (obj.size == 2 && obj.contains "structuredTypeState")
  let tables ← obj.get? "tables"
  return (Lean.Json.mkObj [("tables",tables)]).compress

/-- PostgreSQL chooses the creation schema separately from its effective
lookup path. Demand a free public relation and row type and the exact
untruncated companion name. Defer collision-adjusted array names. -/
def Available (s : StructuredTypeContract.State) (ns : Option Name) (n : Name) : Prop :=
  s.catalog.creationSchema = some "public" ∧
  (StructuredTypeContract.creation s (ns.toList ++ [n])).toOption = some ("public",n) ∧
  n ∈ s.closedRelations ∧ ("public",n) ∉ s.existingRelations ∧
  (BaseTypeContract.existing s.catalog "public" n).isNone = true ∧
  (BaseTypeContract.arrayName s.catalog "public" n).toOption = some ("_" ++ n) ∧
  (s.composites.map (·.relation)).Nodup

instance (s ns n) : Decidable (Available s ns n) := by
  unfold Available
  infer_instance

/-- Alias substitution keeps the nominal type of each expression.
A non-null constructor still produces a nullable view attribute. -/
inductive Stored : List Name → List Field → List (Name × Field) → Prop where
  | nil : Stored aliases [] []
  | cons {aliases : List Name} (name : Name) (label : name = aliases.head?.getD suggested)
      (ok : DDLContract.exactName name = true) (rest : Stored aliases.tail fields attrs) :
      Stored aliases (.composite ns ty suggested false :: fields)
        ((name,.composite ns ty name true) :: attrs)

theorem Stored.width (h : Stored aliases fields attrs) : attrs.length = fields.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

private def store? : (aliases : List Name) → (fields : List Field) →
    Option {attrs // Stored aliases fields attrs}
  | _,[] => some ⟨[],.nil⟩
  | aliases,.composite _ _ suggested false :: fields => do
    let name := aliases.head?.getD suggested
    if ok : DDLContract.exactName name = true then
      let rest ← store? aliases.tail fields
      return ⟨_,.cons name rfl ok rest.property⟩
    none
  | _,_ => none

structure Certificate (schema : String) (cmd : ViewStatement) where
  ns : Option Name
  name : Name
  aliases : List Name
  query : Advanced.Query
  written : cmd = .create ns name aliases query
  child : SuppliedCompositeCasts.Certificate schema query
  rawTables : String
  projected : tableInput? schema = some rawTables
  header : SuppliedView.Header rawTables child.tables (ViewContract.target ns name)
  fresh : Available child.state ns name
  width : child.fields.length ≤ 1600
  stored : List (Name × Field)
  materialized : Stored aliases child.fields stored
  issue : Option Diagnostic
  proof : SuppliedCompositeView.Decision aliases child.fields.length stored issue

def Certificate.after (c : Certificate schema cmd) : ViewContract.Catalog :=
  if c.issue.isSome then [] else [ViewContract.target c.ns c.name]

def Certificate.columns (c : Certificate schema cmd) : List Field :=
  if c.issue.isSome then [] else c.stored.map Prod.snd

def check? (schema : String) (cmd : ViewStatement) : Option (Certificate schema cmd) := do
  match written : cmd with
  | .create ns name aliases q =>
    let some ⟨raw,projected⟩ := (tableInput? schema).attach | none
    let child ← SuppliedCompositeCasts.check? schema q
    if ok : SuppliedView.Header raw child.tables (ViewContract.target ns name) ∧
        Available child.state ns name ∧ child.fields.length ≤ 1600 then
      let attrs ← store? aliases child.fields
      let verdict := SuppliedCompositeView.decideAliases aliases child.fields.length attrs.val
      return ⟨ns,name,aliases,q,written,child,raw,projected,ok.1,ok.2.1,ok.2.2,
        attrs.val,attrs.property,verdict.val,verdict.property⟩
    none
  | _ => none

def parsePostgreSQL? (schema source : String) :=
  SuppliedView.parsePostgreSQL? (check? schema) source

end SQLean.SuppliedStructuredView
