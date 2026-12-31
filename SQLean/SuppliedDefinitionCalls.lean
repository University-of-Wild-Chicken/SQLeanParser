import SQLean.SuppliedAbsentCall
import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.Relations
import SQLean.RoutineContract.CompositeArguments
import SQLean.RoutineContract.PolymorphicViewCalls
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.AdvancedParser

/-! Resolution of a missing function during SQL definition analysis.
PostgreSQL has already entered the function being validated into pg_proc.
Its own name and the fields of a composite argument are possible bindings
even in a database that had no user routines before CREATE FUNCTION. -/
namespace SQLean.SuppliedDefinitionCalls
open Advanced SelectContract SuppliedAbsentCall RoutineContract

def conditions := SuppliedAbsentCall.conditions ++ [
  "The target is available in public with ordinary privileges, no temporary objects and no concurrent catalog changes. SQL functions use the stock validator with check_function_bodies enabled."]

structure Inventory (schema : String) (s : Snapshot) : Prop where
  ordinary : definitionInput schema = true
  empty : s.registry.definitions = []
  publicRows : s.tables.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) = true
  unique : (s.tables.map CatalogTable.name).Nodup

private def inventory? (schema : String) (s : Snapshot) : Option (PLift (Inventory schema s)) := do
  if h : definitionInput schema = true ∧ s.registry.definitions = [] ∧
      s.tables.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) = true ∧
      (s.tables.map CatalogTable.name).Nodup then
    return ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  none

/-- The SQL parameter is outside the SELECT range table. Restrict the
body to a single application to that parameter with no FROM clause. -/
structure Application where
  arg : RoutineArgument
  callee : Name
  actual : Advanced.Expr

def application? (r : Routine) : Option Application := do
  let [arg] := r.arguments | none
  let .table [_] := r.result | none
  guard (r.schema.all (· == "public") && !r.replace && r.defaults.isEmpty &&
    (r.properties.isEmpty || (r.properties matches [.volatility _])) &&
    bodyAccessSupported r && !hasPolySignature r)
  let .quoted [.query ⟨.select ⟨[.expression (.call [callee] [actual]) alias],none,none,[],none,false,[]⟩,
      [],false,[],none,offset,[],false⟩] := r.body | none
  guard (alias.all exactIdentifier && (offset.isNone || offset == some (.literal (.int 0))) &&
    exactIdentifier callee && !callee.startsWith "_")
  match actual with
  | .column none n none => guard (arg.name == some n && r.name != n)
  | .parameter (.numbered 1) => pure ()
  | _ => none
  return ⟨arg,callee,actual⟩

def Application.site (a : Application) : Site := ⟨a.callee,[],[a.actual],none⟩

/-- In addition to the ordinary search path, consider the just-created
routine and function-style selection of a field of the bound input. -/
inductive Binding (s : Snapshot) (r : Routine) (a : Application)
    (row : CompositeArguments.Row) : Prop where
  | registered (visible : Candidate s .empty a.site)
  | recursive (self : a.callee = r.name)
  | attribute (member : a.callee ∈ row.columns.map OutputColumn.name)
  | system (member : a.callee ∈ systemFields)

structure BodyFailure (schema : String) (r : Routine) where
  snapshot : Snapshot
  supplied : decode? schema = some snapshot
  catalog : Inventory schema snapshot
  call : Application
  syntaxWitness : application? r = some call
  header : headerSupportedWith r (fun arg =>
    (CompositeArguments.resolveRow? false snapshot.tables arg).isSome) = true
  output : OutputColumn
  result : outputColumns? r = some [output]
  row : CompositeArguments.Row
  parameter : CompositeArguments.resolveRow? false snapshot.tables call.arg = some row
  missing : ¬ Binding snapshot r call row

def body? (schema : String) (r : Routine) : Option (BodyFailure schema r) := do
  match supplied : decode? schema, shape : application? r with
  | some s, some a =>
    let ctx ← inventory? schema s
    if header : headerSupportedWith r (fun arg =>
        (CompositeArguments.resolveRow? false s.tables arg).isSome) then
      match param : CompositeArguments.resolveRow? false s.tables a.arg, out : outputColumns? r with
      | some row, some [col] =>
        let absent ← absent? s .empty a.site
        if fields : a.callee ≠ r.name ∧ a.callee ∉ row.columns.map OutputColumn.name ∧
            a.callee ∉ systemFields then
          return ⟨s,supplied,ctx.down,a,shape,header,col,out,row,param,by
            rintro (⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩)
            · exact absent.down m
            · exact fields.1 m
            · exact fields.2.1 m
            · exact fields.2.2 m⟩
        none
      | _, _ => none
    else none
  | _, _ => none

/-- Relation lookup precedes target transformation. A pg_catalog index
shadows a public table of the same name, but cannot be read as a table.
Its name need not occur in the type inventory. -/
def unqualified (v : PolymorphicViewCalls.View) : Bool :=
  v.src matches .table _ _ _ none

inductive Obstruction (schema : String) (v : PolymorphicViewCalls.View)
    (q : Advanced.Query) where
  | index (path : unqualified v = true)
      (stock : v.table ∈ InitialCatalog.Administration.indexes)
  | call (visible : v.table ∉ InitialCatalog.relationNames ∧ v.table ∉ InitialCatalog.catalogNames)
      (child : Refutation schema q)

private def obstruction? (schema : String) (v : PolymorphicViewCalls.View)
    (q : Advanced.Query) : Option (Obstruction schema v q) := do
  if idx : unqualified v = true ∧ v.table ∈ InitialCatalog.Administration.indexes then
    return .index idx.1 idx.2
  if base : v.table ∉ InitialCatalog.relationNames ∧ v.table ∉ InitialCatalog.catalogNames then
    return .call base (← SuppliedAbsentCall.check? schema q)
  none

structure ViewFailure (schema : String) (cmd : ViewStatement) where
  view : PolymorphicViewCalls.View
  shape : PolymorphicViewCalls.view? (.view cmd) = some view
  query : Advanced.Query
  owner : Option Name
  definition : cmd = .create owner view.name view.aliases query
  snapshot : Snapshot
  supplied : decode? schema = some snapshot
  catalog : Inventory schema snapshot
  namespaceValid : ViewContract.inventoryValid snapshot.tables [] = true
  ordinary : ViewContract.ordinaryName view.target = true
  available : ViewContract.baseObject snapshot.tables view.target = false
  source : view.table ∈ snapshot.tables.map CatalogTable.name
  problem : Obstruction schema view query

def view? (schema : String) (cmd : ViewStatement) : Option (ViewFailure schema cmd) := do
  match eq : cmd with
  | .create owner name aliases q =>
    match shape : PolymorphicViewCalls.view? (.view cmd), supplied : decode? schema with
    | some v, some s =>
      let ctx ← inventory? schema s
      if h : name = v.name ∧ aliases = v.aliases ∧
          ViewContract.inventoryValid s.tables [] = true ∧
          ViewContract.ordinaryName v.target = true ∧
          ViewContract.baseObject s.tables v.target = false ∧
          v.table ∈ s.tables.map CatalogTable.name then
        return ⟨v,shape,q,owner,by rw [eq,h.1,h.2.1],s,supplied,ctx.down,h.2.2.1,h.2.2.2.1,
          h.2.2.2.2.1,h.2.2.2.2.2,← obstruction? schema v q⟩
      none
    | _, _ => none
  | _ => none

inductive Failure (schema : String) : Advanced.Statement → Type where
  | body (proof : BodyFailure schema r) : Failure schema (.routine r)
  | view (proof : ViewFailure schema cmd) : Failure schema (.view cmd)

def Failure.name : Failure schema stmt → Name
  | .body b => b.call.callee
  | .view v => match v.problem with
    | .index .. => v.view.table
    | .call _ child => child.input.site.name

def Failure.isIndex : Failure schema stmt → Bool
  | .view v => (v.problem matches .index ..)
  | .body _ => false

def Failure.stage : Failure schema stmt → String
  | .body _ => "sql-body"
  | .view _ => "view-definition"

def check? (schema : String) : (stmt : Advanced.Statement) → Option (Failure schema stmt)
  | .routine r => (body? schema r).map .body
  | .view cmd => (view? schema cmd).map .view
  | _ => none

structure Rejected (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  failure : Failure schema statement

def parsePostgreSQL? (schema source : String) : Option (Rejected schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt => return ⟨grammar,actions,stmt,parsed,← check? schema stmt⟩
    | .error _ => none
  else none

end SQLean.SuppliedDefinitionCalls
