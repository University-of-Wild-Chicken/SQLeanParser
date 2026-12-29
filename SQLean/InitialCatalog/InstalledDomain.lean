import SQLean.InitialCatalog.Definitions
import SQLean.WrittenDomainContract.Checker
import Lean.Data.Json

/-! Independent domain registration in the empty public namespace. The
written-domain transition supplies namespace, base type, typmod, collation
and array allocation. The rules below bind the additional expressions. -/
namespace SQLean.InitialCatalog.InstalledDomain
open Advanced
open WrittenDomainContract (CatalogType Entry State TypeId)
open Lean (Json toJson)

private def scalar (name : Name) (collation : Option Name) : List CatalogType :=
  let a : TypeId := ⟨"pg_catalog","_" ++ name⟩
  let c := collation.map fun n => TypeDefinitionContract.Id.mk "pg_catalog" n
  [⟨⟨"pg_catalog",name⟩,"b",some a,c,true⟩,⟨a,"b",none,c,true⟩]

private def inventory (name : Name) : State :=
  let types := scalar "name" (some "C") ++ scalar "varchar" (some "default") ++ scalar "timestamptz" none
  {database := "postgres", actor := "sqlean_test", superuser := true, ownedRoles := []
   schemas := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"]
   createSchemas := ["public"], creationSchema := some "public", searchPath := ["pg_catalog","public"]
   closedNames := [name,"_" ++ name] ++ types.map (·.id.name)
   temporarySchema := none, closedRoutines := [], routines := [], stockScalars := true
   types, collations := [⟨"pg_catalog","C"⟩,⟨"pg_catalog","default"⟩,⟨"pg_catalog","POSIX"⟩]
   domains := []}

private def written? : Advanced.Statement → Option WrittenDomain
  | .typeDefinition d => WrittenDomainContract.ofTypeDefinition d
  | .writtenDomain d => some d
  | _ => none

inductive Binding where
  | identifier
  | timestamp (precision : Option Nat)
  | membership (label : Name) (items : List String)
  deriving BEq, DecidableEq, Repr

private def string? : Advanced.Expr → Option String
  | .literal (.text s) => do
    guard (!s.toList.contains '\u0000' && !s.toList.contains '\\')
    return s
  | _ => none

/-- PostgreSQL resolves COLLATE before binding the CHECK, in either
source order. A single IN operand is a different operator tree. -/
private def prepare? (stmt : Advanced.Statement) : Option (State × WrittenDomain × Binding) := do
  let some ⟨path,.create (.named t) cs⟩ := written? stmt | none
  let name ← match path with
    | [n] | ["public",n] => some n
    | _ => none
  guard (DDLContract.exactName name && !catalogNames.contains name &&
    !catalogNames.contains ("_" ++ name) && !t.setOf && !t.arrayKeyword && t.bounds.isEmpty)
  let state := inventory name
  let header := fun clauses => WrittenDomain.mk path (.create (.named t) clauses)
  match SelectContract.typeNameLabel t.base.name, WrittenDomainContract.orderedClauses cs with
  | "name",[] => return (state,header [],.identifier)
  | "timestamptz",[.rule ⟨none,.defaultValue (.contextValue (.currentTimestamp p)),[]⟩] =>
    guard (p.all (· <= 6))
    return (state,header [],.timestamp p)
  | "varchar",[.rule ⟨none,.collate coll,[]⟩,
      .rule ⟨some label,.check (.inList (.column none "value" none) values),[]⟩] =>
    guard (DDLContract.exactName label && values.length >= 2)
    let items ← values.mapM string?
    return (state,header [.rule ⟨none,.collate coll,[]⟩],.membership label items)
  | _,_ => none

/-- The VARCHAR check has a scalar-array equality operator. The domain
collation belongs to pg_type. VALUE in the check has the base collation. -/
def Binding.apply? (b : Binding) (e : Entry) : Option Entry := do
  guard (e.id.schema == "public" && e.dimensions == 0 && e.values == some [] &&
    e.defaultValue.isNone && e.expressionChecks.isEmpty && e.constraints.isEmpty)
  match b with
  | .identifier =>
    guard (e.base == ⟨"pg_catalog","name"⟩ && e.collation == some ⟨"pg_catalog","C"⟩)
    return e
  | .timestamp p =>
    guard (e.base == ⟨"pg_catalog","timestamptz"⟩)
    let precision := (p.map fun n => "(" ++ toString n ++ ")").getD ""
    return {e with defaultValue := some ("CURRENT_TIMESTAMP" ++ precision)}
  | .membership label items =>
    guard (e.base == ⟨"pg_catalog","varchar"⟩ && e.collation.isSome)
    let xs := items.map fun s => "'" ++ s.replace "'" "''" ++ "'::character varying"
    let expression := "((VALUE)::text = ANY ((ARRAY[" ++ String.intercalate ", " xs ++ "])::text[]))"
    return {e with expressionChecks := [⟨label,expression,true,true⟩]}

structure Certificate (stmt : Advanced.Statement) where
  state : State
  header : WrittenDomain
  binding : Binding
  resolved : prepare? stmt = some (state,header,binding)
  after : State
  registered : WrittenDomainContract.Transition state header after
  base : Entry
  created : after.domains = [base]
  row : Entry
  bound : binding.apply? base = some row
  valid : WrittenDomainContract.legal {after with domains := [row]} = true

def check? (stmt : Advanced.Statement) : Option (Certificate stmt) := do
  let ⟨(s,cmd,b),resolved⟩ ← (prepare? stmt).attach
  let .ok c := WrittenDomainContract.check s cmd | none
  match h : c.after.domains with
  | [e] =>
    let ⟨row,bound⟩ ← (b.apply? e).attach
    if valid : WrittenDomainContract.legal {c.after with domains := [row]} = true then
      return ⟨s,cmd,b,resolved,c.after,c.valid,e,h,row,bound,valid⟩
    none
  | _ => none

theorem Certificate.unique (a b : Certificate stmt) : a.row = b.row := by
  rcases a with ⟨s,h,t,p,r,u,x,m,y,n,_⟩
  rcases b with ⟨s',h',t',p',r',u',x',m',y',n',_⟩
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans p')) |>.imp_right Prod.mk.inj
  have eq := Except.ok.inj (u.2.1.symm.trans u'.2.1)
  subst r'
  have eq := (List.cons.inj (m.symm.trans m')).1
  subst x'
  exact Option.some.inj (n.symm.trans n')

def Certificate.json (c : Certificate stmt) : Json :=
  let row := c.row
  let constraint := match row.expressionChecks with
    | [x] => Json.mkObj [("name",toJson x.name),("expression",toJson x.expression),
        ("validated",toJson x.validated),("operator",toJson 98),("function",toJson 67),
        ("inputCollation",toJson 100)]
    | _ => Json.null
  Json.mkObj [("name",toJson row.id.name),("schema",toJson row.id.schema),("owner",toJson row.owner),
    ("base",toJson row.base.name),("modifier",toJson row.modifier),("dimensions",toJson row.dimensions),
    ("array",toJson (TypeDefinitionContract.arrayId row.id).name),
    ("collation",toJson (row.collation.map (·.name))),("notNull",toJson row.notNull),
    ("defaultValue",toJson row.defaultValue),("check",constraint)]

def Certificate.conditions (_ : Certificate stmt) : List String :=
  Definitions.conditions ++ ["One independent CREATE DOMAIN in public, with the stock name, timestamptz and varchar types, text equality and array casts. No dependent values exist. CURRENT_TIMESTAMP is stored without evaluating the clock."]

end SQLean.InitialCatalog.InstalledDomain
