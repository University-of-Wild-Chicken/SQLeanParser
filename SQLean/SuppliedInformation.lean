import SQLean.SystemAttributeContract.Spec
import SQLean.SuppliedRelation
import SQLean.InitialCatalog.SystemRelations

/-! A qualified information_schema view does not become an absent table
when a caller provides descriptors for ordinary application tables. -/
namespace SQLean.SuppliedInformation
open Advanced SelectContract
open InitialCatalog.SystemRelations

abbrev Col := PgCatalogContract.Field

def conditions := [
  "Application tables are ordinary public relations and the PostgreSQL 16.15 system views and domains retain their stock descriptors.",
  "Schema access, view privileges, planning and evaluation are external conditions."]

structure Range where
  alias : Name
  names : List Name
  fields : Option (List Col)

private def range (name : Name) (cs : List Col) : Range :=
  ⟨name,cs.map (·.name),some cs⟩

private def joined (k : JoinKind) (c : JoinCondition) : Bool :=
  match k,c with
  | .cross,.comma | .cross,.none => true
  | .cross,_ => false
  | _,.on .null | _,.on (.literal (.bool _)) => true
  | _,_ => false

inductive Source (ts : Catalog) : Advanced.From → List Range → Prop where
  | view (live : d ∈ informationViews) (label : a.all TableNamespace.idOK = true) :
      Source ts (.table d.name a [] (some "information_schema")) [range (a.getD d.name) d.fields]
  | app (ordinary : ns.all (· == "public") = true)
      (bound : SourceValid .basicV37 ts [] [] (some (.table n a cs ns)) s []) :
      Source ts (.table n a cs ns) [⟨a.getD n,s.output.map (·.name),none⟩]
  | join (left : Source ts l xs) (right : Source ts r ys) (test : joined k c = true)
      (distinct : ((xs ++ ys).map (·.alias)).Nodup) :
      Source ts (.join k l r c) (xs ++ ys)

private def source? (ts : Catalog) :
    Nat → (src : Advanced.From) → Option {rs // Source ts src rs}
  | 0,_ => none
  | _+1,.table n a [] (some "information_schema") => do
    let some ⟨d,live⟩ := informationViews.attach.find? (fun d => d.val.name == n) | none
    if same : d.name = n then
      if label : a.all TableNamespace.idOK = true then
        return ⟨[range (a.getD d.name) d.fields],by rw [← same]; exact .view live label⟩
    none
  | _+1,.table n a cs ns => do
    if publicName : ns.all (· == "public") = true then
      let c ← (checkSource 128 .basicV37 ts [] [] (some (.table n a cs ns))).toOption
      if clean : c.uses = [] then return ⟨_,.app publicName (clean ▸ c.valid)⟩
    none
  | fuel+1,.join k l r c => do
    let x ← source? ts fuel l
    let y ← source? ts fuel r
    if h : joined k c = true ∧ ((x.val ++ y.val).map (·.alias)).Nodup then
      return ⟨_,.join x.property y.property h.1 h.2⟩
    none
  | _,_ => none

private def project (rs : List Range) : Advanced.SelectItem → Option Col
  | .expression (.column q n none) a => do
    let [r] := rs.filter (fun r => q.all (· == r.alias) && r.names.contains n) | none
    let [f] := (← r.fields).filter (·.name == n) | none
    guard (a.all TableNamespace.idOK && f.nullable)
    return {f with name := a.getD n}
  | _ => none

inductive Derivation (ts : Catalog) (q : Advanced.Query) : List Col → Prop where
  | system (refs : List (Option Name × Name))
      (collect : Advanced.queryTableReferences 1024 q = refs)
      (visible : (!refs.isEmpty && refs.all (fun (ns,n) => ns.all (· == "pg_catalog") &&
        ["pg_class","pg_attribute"].contains n && !ts.any (·.name == n))) = true)
      (cert : InformationCertificate q) : Derivation ts q cert.fields
  | mixed (shape : q = ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩)
      (binding : Source ts src rs) (tables : rs.any (·.fields.isNone) = true)
      (output : items.mapM (project rs) = some fields)
      (width : 0 < fields.length ∧ fields.length ≤ 1664) : Derivation ts q fields

structure Certificate (schema : String) (q : Advanced.Query) where
  tables : Catalog
  supplied : PLpgSQL.LocalValue.tablesOnly schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  ordinary : SystemAttributeContract.ordinary tables = true
  env : EnvironmentEvidence .basicV37 tables []
  fields : List Col
  valid : Derivation tables q fields

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  if supplied : PLpgSQL.LocalValue.tablesOnly schema then
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      if ord : SystemAttributeContract.ordinary ts then
        guard (ts.all fun t => t.schema.getD "public" == "public")
        let env ← (checkEnvironment .basicV37 ts []).toOption
        let refs := Advanced.queryTableReferences 1024 q
        if ok : (!refs.isEmpty && refs.all (fun (ns,n) => ns.all (· == "pg_catalog") &&
            ["pg_class","pg_attribute"].contains n && !ts.any (·.name == n))) then
          let c ← informationCheck? q
          return ⟨ts,supplied,decoded,ord,env.down,c.fields,.system refs rfl ok c⟩
        match shape : q with
        | ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
          let .ok _ := RenderContract.inspectQuery q | none
          let r ← source? ts 128 src
          let some ⟨out,h⟩ := (items.mapM (project r.val)).attach | none
          if ok : r.val.any (·.fields.isNone) = true ∧ 0 < out.length ∧ out.length ≤ 1664 then
            return ⟨ts,supplied,decoded,ord,env.down,out,.mixed shape r.property ok.1 h ok.2⟩
          none
        | _ => none
      none
    | _ => none
  none

end SQLean.SuppliedInformation
