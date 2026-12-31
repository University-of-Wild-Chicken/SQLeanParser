import SQLean.SuppliedCompositeScopes
import SQLean.StructuredTypeContract.Checker

/-! A cast of a row constructor to a standalone composite checks each
live attribute in catalog order. Table rows have nominal identities.
Equal column lists do not justify substituting a different row type. -/
namespace SQLean.SuppliedCompositeCasts
open Advanced SelectContract
open SystemAttributeContract (Field)
open StructuredTypeContract (State Composite Attribute Ty)

def profileName := "sqlean-pg16-supplied-composite-casts-v0.1"

def conditions := [
  "The supplied table descriptors and structured type snapshot describe the same visible PostgreSQL 16.15 relations, types and search path.",
  "Composite attributes are the live user attributes in physical order. Table row types are ordinary and no competing casts, hooks or temporary names alter lookup.",
  "The result describes query analysis. Reading table data and checking execution privileges are external."]

private def application (s : State) (ns : Option Name) (n : Name) : Option Ty := do
  guard (BaseTypeContract.exact n && ns.all BaseTypeContract.exact)
  let t ← (BaseTypeContract.lookupType s.catalog (ns.toList ++ [n])).toOption
  guard (t.kind == "c" && t.schema == "public" && t.oid < 2^32 &&
    s.existingRelations.contains (t.schema,t.name) && s.typeUsage.contains t.oid)
  return t

private def ordinary (s : State) (ts : Catalog) : Bool :=
  SystemAttributeContract.ordinary ts && s.catalog.searchPath == ["pg_catalog","public"] &&
  ts.all (fun t => t.schema.getD "public" == "public" &&
    (application s (some "public") t.name).any (fun ty => !s.composites.any (·.type == ty.oid)))

/-- The structured catalog independently confirms the schema of
each application relation. Supply that evidence to qualified lookup. -/
private def qualified (ts : Catalog) : Catalog :=
  ts.map fun t => {t with schema := some (t.schema.getD "public")}

private def tableRow (s : State) (scope : SelectContract.Scope) (name : Name) (star : Bool) : Option Ty := do
  let some (.composite ns n _ false) := SuppliedCompositeScopes.whole? [scope] name star | none
  application s (some ns) n

/-- An unqualified variable follows column lookup. The star inside
an explicit cast identifies the whole relation without expanding it. -/
private def operand (s : State) (scope : SelectContract.Scope) : Advanced.Expr → Option Ty
  | .column none ref none => tableRow s scope ref false
  | .cast arg ⟨.named ns name,[]⟩ => do
    let src ← match arg with
      | .column none ref none => tableRow s scope ref false
      | .pgScalar (.recordStar [ref]) [] => tableRow s scope ref true
      | _ => none
    let dst ← application s ns name
    guard (src.oid == dst.oid)
    return src
  | _ => none

inductive Matches (s : State) (scope : SelectContract.Scope) :
    List Advanced.Expr → List Attribute → Prop where
  | nil : Matches s scope [] []
  | cons (bound : operand s scope e = some t)
      (exactType : a.oid = t.oid) (plain : a.modifier = -1 ∧ a.collation = 0)
      (rest : Matches s scope es attrs) : Matches s scope (e::es) (a::attrs)

private def align? (s : State) (scope : SelectContract.Scope) :
    (es : List Advanced.Expr) → (attrs : List Attribute) → Option (PLift (Matches s scope es attrs))
  | [],[] => some ⟨.nil⟩
  | e::es,a::attrs => do
    let some ⟨t,ht⟩ := (operand s scope e).attach | none
    if h : a.oid = t.oid ∧ a.modifier = -1 ∧ a.collation = 0 then
      return ⟨.cons ht h.1 h.2 (← align? s scope es attrs).down⟩
    none
  | _,_ => none

private def layoutOK (layout : Composite) : Bool :=
  layout.relation > 0 && layout.relation < 2^32 && !layout.attributes.isEmpty &&
  layout.attributes.length ≤ 1600 && (layout.attributes.map (·.name)).Nodup &&
  layout.attributes.all (fun a => BaseTypeContract.exact a.name)

inductive Projection (s : State) (scope : SelectContract.Scope) :
    List Advanced.SelectItem → List Field → Prop where
  | nil : Projection s scope [] []
  | cons (target : application s ns name = some ty)
      (layout : c ∈ s.composites) (nominal : c.type = ty.oid) (legal : layoutOK c = true)
      (label : alias.all BaseTypeContract.exact = true)
      (args : Matches s scope es c.attributes) (rest : Projection s scope items out) :
      Projection s scope (.expression (.cast (.row es) ⟨.named ns name,[]⟩) alias :: items)
        (.composite ty.schema ty.name (alias.getD "row") false :: out)

private def project (s : State) (scope : SelectContract.Scope) :
    (items : List Advanced.SelectItem) → Option {out // Projection s scope items out}
  | [] => some ⟨[],.nil⟩
  | .expression (.cast (.row es) ⟨.named ns name,[]⟩) alias :: items => do
    let some ⟨ty,target⟩ := (application s ns name).attach | none
    let some ⟨c,mem⟩ := s.composites.attach.find? (fun c => c.val.type == ty.oid) | none
    if h : c.type = ty.oid ∧ layoutOK c = true ∧ alias.all BaseTypeContract.exact = true then
      let args ← align? s scope es c.attributes
      let rest ← project s scope items
      return ⟨_,.cons target mem h.1 h.2.1 h.2.2 args.down rest.property⟩
    none
  | _ => none

private def form (items : List Advanced.SelectItem) (src : Advanced.From) : Advanced.Query :=
  ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩

structure Certificate (schema : String) (q : Advanced.Query) where
  tables : Catalog
  state : State
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  catalog : StructuredTypeContract.decode schema = .ok (some state)
  legal : StructuredTypeContract.legal state = true
  ordinaryRows : ordinary state tables = true
  env : EnvironmentEvidence .basicV37 (qualified tables) []
  src : Advanced.From
  items : List Advanced.SelectItem
  shape : q = form items src
  width : 0 < items.length ∧ items.length ≤ 1664
  scope : SelectContract.Scope
  binding : SourceValid .basicV37 (qualified tables) [] [] (some src) scope []
  fields : List Field
  valid : Projection state scope items fields

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match shape : q with
  | ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (src matches .table ..)
    if width : 0 < items.length ∧ items.length ≤ 1664 then
      let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
      guard (obj.size == 2 && obj.contains "tables" && obj.contains "structuredTypeState")
      match decoded : Advanced.decodeCatalogJson schema, catalog : StructuredTypeContract.decode schema with
      | .ok ts,.ok (some s) =>
        if valid : StructuredTypeContract.legal s = true ∧ ordinary s ts = true then
          let env ← (checkEnvironment .basicV37 (qualified ts) []).toOption
          let input ← (checkSource 128 .basicV37 (qualified ts) [] [] (some src)).toOption
          if clean : input.uses = [] then
            let result ← project s input.scope items
            return ⟨ts,s,decoded,catalog,valid.1,valid.2,env.down,src,items,shape,width,
              input.scope,clean ▸ input.valid,result.val,result.property⟩
        none
      | _,_ => none
    none
  | _ => none

end SQLean.SuppliedCompositeCasts
