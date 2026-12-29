import SQLean.SchemaContract.Spec
import SQLean.TriggerContract.Spec
import SQLean.DDLContract.SchemaCreateSpec
import SQLean.ViewDefinitionContract.Spec
import SQLean.SequenceContract.Spec
import SQLean.IndexDefinitionContract.Spec

namespace SQLean.SchemaElementContract
open Advanced SelectContract

def profileName := "sqlean-pg16-schema-elements-v0.1"

/-- The header role reduces first, children next in source order, and the
conditional-schema restriction last, before PostgreSQL reorders its children. -/
def actionError (cmd : CreateSchema) (es : List SchemaElement) : Option String := Id.run do
  let role := match cmd.target with | .named _ r => r | .authorization r => some r
  if role == some (.named "none") then return some "42939"
  for e in es do
    match e with
    | .table t => if let some code := DDLContract.actionError (.createTable t) then return some code
    | .trigger t => if let some code := TriggerContract.actionError t then return some code
    | _ => pure ()
  if cmd.ifNotExists && !es.isEmpty then return some "0A000"
  return none

def rank : SchemaElement → Nat
  | .sequence _ => 0 | .table _ => 1 | .view _ => 2
  | .index _ | .indexDefinition _ => 3 | .trigger _ => 4 | .grant _ | .extendedGrant _ => 5

/-- The PostgreSQL utility prepass preserves source order within each family. -/
def scheduled (elements : List SchemaElement) :=
  (List.range 6).flatMap fun i => elements.filter (fun e => rank e == i)

def namespaceOf : SchemaElement → Option Name
  | .sequence c => c.target.schema | .table c => c.schema | .view d => d.schema
  | .indexDefinition c => c.target.schema
  | .index c => c.schema | .trigger c => c.relation.schema | .grant _ | .extendedGrant _ => none

/-- Objects created in this schema. Earlier tables and views form the local query environment. -/
structure Objects where
  ns : TableNamespace.State
  outer : Option TableNamespace.State := none
  tables : Catalog := []
  views : ViewDefinitionContract.State := {}
  sequences : List (Name × SequenceContract.Parameters × TablePersistence) := []
  indexes : List IndexContract.Entry := []
  indexLayout : Option IndexDefinitionContract.Layout := none
  writtenIndexes : List IndexDefinitionContract.Entry := []

def initial (ns : Name) (outer : Option TableNamespace.State) (indexLayout : Option IndexDefinitionContract.Layout := none) : Objects :=
  {ns := ⟨ns,[ns],[ns],[ns],[],[]⟩, outer,indexLayout}

/-- Temporary relations and implicit pg_catalog can precede an explicitly prepended namespace. -/
def localVisibility (s : Objects) : Bool :=
  if s.ns.relations.isEmpty then true else
    s.outer.any fun out => TableNamespace.wellFormed out && s.ns.relations.all fun (_,n) =>
      !out.relations.any (fun (sc,id) => id == n && (sc == "pg_catalog" || sc == "pg_temp" || sc.startsWith "pg_temp_"))

def sequenceAfter (s : Objects) (c : SequenceDDL) (params : SequenceContract.Parameters) : Objects :=
  {s with
    ns := {s.ns with relations := s.ns.relations ++ [(s.ns.creationSchema,c.target.name)]}
    sequences := s.sequences ++ [(c.target.name,params,c.persistence)]}

def viewAfter (s : Objects) (d : ViewDefinition) (id : Name × Name) (cols : List OutputColumn) : Objects :=
  let ns := {s.ns with
    relations := s.ns.relations ++ [id]
    types := s.ns.types ++ [id,(id.1,"_" ++ id.2)]}
  {s with ns, views := {s.views with views := s.views.views ++ [⟨id.1,id.2,true,ViewContract.viewColumns d.aliases cols⟩]}}

def indexState (s : Objects) : IndexContract.State :=
  let previous : IndexContract.State := ⟨s.indexes,[]⟩
  let known := IndexContract.objectNames s.tables previous
  {previous with otherRelations := (s.ns.relations.map fun (ns,n) => ⟨ns,n⟩).filter fun r => !known.contains r}

def indexAfter (s : Objects) (c : IndexContract.Certificate p s.tables (some (indexState s)) cmd) : Objects :=
  let id := (c.requested.schema,c.requested.name)
  {s with
    ns := {s.ns with relations := if c.created then s.ns.relations ++ [id] else s.ns.relations}
    tables := c.afterTables, indexes := c.after.indexes}

def scopedIndex (s : Objects) (cmd : CreateIndexDefinition) : CreateIndexDefinition :=
  {cmd with target := {cmd.target with schema := some s.ns.creationSchema}}

def writtenIndexAfter (s : Objects) (c : IndexDefinitionContract.Certificate p s.tables (some (indexState s)) s.indexLayout cmd) : Objects :=
  let id := (c.entry.schema,c.entry.name)
  {s with
    ns := {s.ns with relations := if c.created then s.ns.relations ++ [id] else s.ns.relations}
    tables := c.afterTables, indexes := c.afterState.indexes
    writtenIndexes := if c.created then s.writtenIndexes ++ [c.entry] else s.writtenIndexes}

inductive Step (p : Profile) (s : Objects) : SchemaElement → Objects → Type where
  | table (c : DDLContract.SchemaCreate.Certificate p s.tables [] s.ns cmd) :
      Step p s (.table cmd) {s with tables := c.outputTables, ns := c.after}
  | view (visible : localVisibility s = true) (c : ViewDefinitionContract.Certificate p s.tables s.ns s.views {cmd with schema := some s.ns.creationSchema})
      (fresh : c.replaced = false)
      (fits : TableNamespace.idOK ("_" ++ c.id.2) = true)
      (arrayFree : (c.id.1,"_" ++ c.id.2) ∉ s.ns.types) :
      Step p s (.view cmd) (viewAfter s cmd c.id c.output)
  | sequence (created : cmd.create = true) (permanent : cmd.persistence ≠ .temporary)
      (name : TableNamespace.idOK cmd.target.name = true)
      (fresh : (s.ns.creationSchema,cmd.target.name) ∉ s.ns.relations)
      (freeType : (s.ns.creationSchema,cmd.target.name) ∉ s.ns.types)
      (options : cmd.options.all SequenceContract.regularOption = true)
      (unique : (cmd.options.map SequenceContract.optionKey).Nodup)
      (unowned : (SequenceContract.ownedOption cmd.options).join = none)
      (bounds : (SequenceContract.parameters none cmd.options).legal = true) :
      Step p s (.sequence cmd) (sequenceAfter s cmd (SequenceContract.parameters none cmd.options))
  | writtenIndex (ordinary : cmd.concurrently = false)
      (c : IndexDefinitionContract.Certificate p s.tables (some (indexState s)) s.indexLayout (scopedIndex s cmd)) :
      Step p s (.indexDefinition cmd) (writtenIndexAfter s c)
  | index (ordinary : cmd.concurrently = false)
      (c : IndexContract.Certificate p s.tables (some (indexState s)) {cmd with schema := some s.ns.creationSchema}) :
      Step p s (.index cmd) (indexAfter s c)

inductive Steps (p : Profile) : Objects → List SchemaElement → Objects → Type where
  | nil : Steps p s [] s
  | cons : Step p s e mid → Steps p mid es out → Steps p s (e :: es) out

/-- CREATE SCHEMA installs a fresh namespace. Its utility transform
qualifies an index or trigger target with that namespace. With no
preceding relation creator, an outer relation cannot satisfy the lookup. -/
inductive Defect where
  | sequenceName | relation | aliases
  deriving Repr, BEq

def Defect.code : Defect → String
  | .sequenceName => "42P07"
  | .relation => "42P01"
  | .aliases => "42P10"

private def simpleSequence (c : SequenceDDL) : Bool :=
  c.create && c.persistence == .permanent && c.options.isEmpty && c.target.schema.isNone

def defect? : List SchemaElement → Option Defect
  | [.sequence a,.sequence b] =>
    if simpleSequence a && simpleSequence b && !b.conditional && a.target.name == b.target.name
    then some .sequenceName else none
  | [.index i] =>
    if i.schema.isNone && !i.concurrently then some .relation else none
  | [.indexDefinition i] =>
    if i.target.schema.isNone && !i.concurrently then some .relation else none
  | [.trigger t] =>
    if t.relation.schema.isNone && t.relation.database.isNone then some .relation else none
  | [.view d] =>
    if d.recursive && !d.aliases.isEmpty && d.query == {body := .select {items := []}} &&
        d.options.isEmpty && d.checkOption.isNone && d.into.isNone && d.persistence == .permanent
    then some .aliases else none
  | _ => none

structure Certificate (p : Profile) (environment : Option SchemaContract.Context)
    (outer : Option TableNamespace.State) (cmd : CreateSchema) (elements : List SchemaElement) (layout : Option IndexDefinitionContract.Layout := none) where
  header : SchemaContract.Certificate environment cmd
  grammarAction : actionError cmd elements = none
  childShape : defect? elements = none
  notConditional : cmd.ifNotExists = false
  created : header.created = true
  nonempty : elements ≠ []
  names : elements.all (fun e => (namespaceOf e).all (· == SchemaContract.schemaName cmd header.requestedOwner)) = true
  after : Objects
  children : Steps p (initial (SchemaContract.schemaName cmd header.requestedOwner) outer layout) (scheduled elements) after

theorem not_certified_of_actionError (err : actionError cmd es = some code) :
    ¬ Nonempty (Certificate p env scope cmd es layout) := by
  rintro ⟨c⟩
  simp [c.grammarAction] at err

theorem defect_excludes_certificate (bad : defect? es = some issue)
    (cert : Certificate p env scope cmd es layout) : False := by
  rw [cert.childShape] at bad
  contradiction

end SQLean.SchemaElementContract
