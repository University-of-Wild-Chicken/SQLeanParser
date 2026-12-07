import SQLean.ViewDefinitionContract.Spec
import SQLean.ViewContract.Checker
import SQLean.SelectContract.Descriptor.Checker

namespace SQLean.ViewDefinitionContract
open Advanced SelectContract

private def sql (code : String) :=
  invalid ("postgresql." ++ code) "PostgreSQL rejects this view definition or catalog transition"

private def outside := unsupported "view_definition.catalog"
  "The view needs additional source, ownership or namespace metadata"

private def reason : Issue → Failure
  | .sql code => sql code | .outside => outside

private def proven (p : Prop) [Decidable p] (e : Failure) : Except Failure (PLift p) :=
  if h : p then return ⟨h⟩ else throw e

private def resolved (r : Result α) : Except Failure {x // r = .ok x} :=
  match r with | .ok x => return ⟨x,rfl⟩ | .error e => throw (reason e)

def check (p : Profile) (tables : Catalog) (ns : TableNamespace.State) (s : State)
    (d : ViewDefinition) (fuel : Nat := 1024) : Except Failure (Certificate p tables ns s d) := do
  if fuel == 0 then throw exhausted
  let ⟨grammar⟩ ← proven (d.recursive → !d.aliases.isEmpty && d.checkOption.isNone) (sql "0A000")
  let ⟨inv⟩ ← proven (legal ns s tables = true) (unsupported "view_definition.environment"
    "The view inventory, search path and supplied relation descriptors must agree")
  let cat := queryCatalog ns s tables
  let q := body d
  if ViewContract.parameterized d.query then throw (sql "42P02")
  let child ← (Descriptor.check p cat [] q fuel).mapError fun err => match err with
    | .invalid diag =>
      if diag.code == "relation_binding" && ns.relations.any (fun (schema,name) =>
          !cat.any (fun t => t.schema == some schema && t.name == name)) then outside else err
    | _ => err
  let ⟨readOnly⟩ ← proven (d.into = none) (sql (if d.recursive then "42601" else "0A000"))
  let ⟨update⟩ ← proven (requestsCheck d = true → updatable cat q = some true)
    (if (updatable cat q).isNone then unsupported "view_definition.updatability"
       "Automatic updatability requires a resolved base-column projection" else sql "0A000")
  unless d.aliases.length ≤ child.output.length do throw (sql "42601")
  let cols := ViewContract.viewColumns d.aliases child.output
  unless (cols.map (·.name)).Nodup do throw (sql "42701")
  let ⟨columns⟩ ← proven (ViewContract.ColumnsValid d.aliases child.output)
    (invalid "view_columns" "View attributes require exact names and determinate collations within the column limit")
  let ⟨logged⟩ ← proven (d.persistence ≠ .unlogged) (sql "42601")
  let ⟨id,found⟩ ← resolved (address ns s cat d)
  let ⟨replaced,previous⟩ ← resolved (replacement ns s id d.replace cols)
  let ⟨opts,settings⟩ ← resolved (reloptions d)
  return ⟨inv,grammar,readOnly,child.output,child.valid,update,columns,logged,id,found,replaced,previous,opts,settings⟩

def definition? (s : Option State) : ViewStatement → Option ViewDefinition
  | .define d => some d
  | .create schema n as_ q => if s.isSome then some ⟨schema,n,as_,q,false,false,.permanent,[],none,none⟩ else none
  | .drop .. => none

def namespaceFor (ns : Option TableNamespace.State) (tables : Catalog) (views : ViewContract.Catalog) (s : State) :=
  ns.getD (defaultNamespace tables ((views ++ s.views.map (fun v => (⟨v.schema,v.name⟩ : ViewContract.ViewName))).eraseDups) s.temporarySchema)

def Evidence (p : Profile) (tables : Catalog) (views : ViewContract.Catalog) (ns : Option TableNamespace.State)
    (s : Option State) (cmd : ViewStatement) : Type :=
  match definition? s cmd with
  | some d => Certificate p tables (namespaceFor ns tables views (s.getD {})) (s.getD {}) d
  | none => ViewContract.Certificate p tables views cmd

def checkIn (p : Profile) (tables : Catalog) (views : ViewContract.Catalog) (ns : Option TableNamespace.State)
    (s : Option State) (cmd : ViewStatement) (fuel : Nat) : Except Failure (Evidence p tables views ns s cmd) := by
  unfold Evidence
  split
  next d _ => exact check p tables (namespaceFor ns tables views (s.getD {})) (s.getD {}) d fuel
  next => exact ViewContract.check p tables views cmd fuel ns

end SQLean.ViewDefinitionContract
