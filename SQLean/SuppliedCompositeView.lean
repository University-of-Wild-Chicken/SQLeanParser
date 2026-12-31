import SQLean.SuppliedCompositeScopes
import SQLean.SuppliedView

/-! A view storing a lateral projection or filtering a table by a
correlated IN subquery. Preserve nominal row identities across both
source and target aliases. Reject bad target aliases only after deriving
the full child projection. -/
namespace SQLean.SuppliedCompositeView
open Advanced SelectContract
open SystemAttributeContract (Field)

def conditions := [
  "The ordinary permanent public tables and their indexes are complete. The public creation namespace has no competing types, views or temporary objects.",
  "Stock pg_catalog precedes public. The supplied base table determines its named row type. Comparison operators and casts are unchanged.",
  "The descriptor covers creation. Privileges, hooks, concurrent changes and evaluation of the stored query are external."]

private def projection (q : Advanced.Query) : Bool :=
  match q with
  | ⟨.values [[.column none _ none]],[],false,[],none,none,[],false⟩
  | ⟨.values [[.pgScalar (.recordStar [_]) []]],[],false,[],none,none,[],false⟩
  | ⟨.select ⟨[.expression (.column none _ none) _],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => true
  | _ => false

def correlated (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.all none none],some src,pred,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q
    | return false
  match src,pred with
  | .join .cross (.table ..) (.derived sub _ _ true) _,none => return projection sub
  | .table ..,some (.inQuery lhs sub) =>
    return (lhs matches .column none _ none | .pgScalar (.recordStar [_]) []) && projection sub
  | _,_ => return false

private def attribute? (tables : Catalog) (alias : Option Name) (f : Field) : Option (Name × Field) := do
  match f with
  | .regular col =>
    let name := alias.getD col.name
    guard (DDLContract.exactName name && col.type.base.arrayElement != .catalogAtom .anonymousRecord &&
      (!col.type.base.collatable || col.collation.isSome))
    return (name,.regular {col with name,type.nullable := true})
  | .composite s t label _ =>
    let name := alias.getD label
    guard (DDLContract.exactName name && tables.any fun base => base.schema == some s && base.name == t)
    return (name,.composite s t name true)
  | .system .. => none

def attributes (tables : Catalog) (aliases : List Name) (out : List Field) :=
  out.zipIdx.mapM fun (f,i) => attribute? tables aliases[i]? f

def excess : Diagnostic := ⟨"postgresql.42601","More view column aliases than query columns"⟩
def duplicate : Diagnostic := ⟨"postgresql.42701","Duplicate view column name"⟩

inductive Decision (aliases : List Name) (width : Nat) (attrs : List (Name × Field)) :
    Option Diagnostic → Prop where
  | tooMany (h : width < aliases.length) : Decision aliases width attrs (some excess)
  | repeated (h : aliases.length ≤ width) (dup : ¬ (attrs.map Prod.fst).Nodup) :
      Decision aliases width attrs (some duplicate)
  | created (h : aliases.length ≤ width) (unique : (attrs.map Prod.fst).Nodup) :
      Decision aliases width attrs none

structure Certificate (schema : String) (cmd : ViewStatement) where
  tables : Catalog
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  ns : Option Name
  name : Name
  aliases : List Name
  query : Advanced.Query
  written : cmd = .create ns name aliases query
  header : SuppliedView.Header schema tables (ViewContract.target ns name)
  shape : correlated query = true
  environment : EnvironmentEvidence .basicV37 (ViewContract.queryCatalog tables) []
  output : List Field
  derived : SuppliedCompositeScopes.Rule (ViewContract.queryCatalog tables)
    (SuppliedCompositeScopes.analyze (ViewContract.queryCatalog tables) 64) [] query output
  width : output.length ≤ 1600
  stored : List (Name × Field)
  materialized : attributes (ViewContract.queryCatalog tables) aliases output = some stored
  issue : Option Diagnostic
  proof : Decision aliases output.length stored issue

def Certificate.after (c : Certificate schema cmd) : ViewContract.Catalog :=
  if c.issue.isSome then [] else [ViewContract.target c.ns c.name]

def Certificate.columns (c : Certificate schema cmd) : List Field :=
  if c.issue.isSome then [] else c.stored.map Prod.snd

private def decideAliases (aliases : List Name) (width : Nat) (attrs : List (Name × Field)) :
    {issue // Decision aliases width attrs issue} :=
  if h : aliases.length ≤ width then
    if unique : (attrs.map Prod.fst).Nodup then ⟨none,.created h unique⟩
    else ⟨some duplicate,.repeated h unique⟩
  else ⟨some excess,.tooMany (Nat.lt_of_not_ge h)⟩

def check? (schema : String) (cmd : ViewStatement) : Option (Certificate schema cmd) := do
  match written : cmd, decoded : Advanced.decodeCatalogJson schema with
  | .create ns name aliases q, .ok ts =>
    if ok : correlated q = true ∧ SuppliedView.Header schema ts (ViewContract.target ns name) then
      let cat := ViewContract.queryCatalog ts
      let .ok env := checkEnvironment .basicV37 cat [] | none
      let some ⟨out,h⟩ := (SuppliedCompositeScopes.analyze cat 65 [] q).attach | none
      if width : out.length ≤ 1600 then
        let some ⟨attrs,ha⟩ := (attributes cat aliases out).attach | none
        let verdict := decideAliases aliases out.length attrs
        return ⟨ts,decoded,ns,name,aliases,q,written,ok.2,ok.1,env.down,out,
          SuppliedCompositeScopes.analyze.rule h,width,attrs,ha,verdict.val,verdict.property⟩
    none
  | _,_ => none

def parsePostgreSQL? (schema source : String) :=
  SuppliedView.parsePostgreSQL? (check? schema) source

end SQLean.SuppliedCompositeView
