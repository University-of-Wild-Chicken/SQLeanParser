import SQLean.CopyContract.Options
import SQLean.WithContract.Spec

namespace SQLean.CopyContract
open Advanced SelectContract

structure Relation where
  schema : Name
  name : Name
  generated : List Name
  selectable : List Name
  insertable : List Name
  updatable : List Name
  deletable : Bool
  rowSecurity : Bool
  freezeEligible : Bool
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  readFiles : Bool
  writeFiles : Bool
  runPrograms : Bool
  relations : List Relation
  deriving Repr, BEq, Inhabited

def wellFormed (tables : Catalog) (s : State) := !s.database.isEmpty &&
  (s.relations.map (fun r => (r.schema,r.name))).Nodup && s.relations.all (fun r =>
    tables.any fun t => t.name == r.name && t.schema == some r.schema &&
      [r.generated,r.selectable,r.insertable,r.updatable].all (fun ns => ns.Nodup && ns.all (t.columns.map Column.name).contains))

def endpoint (s : State) (input : Bool) : CopyEndpoint → Except Error Unit
  | .program _ => if s.runPrograms then pure () else throw .privilege
  | .file f => do
    unless (if input then s.readFiles else s.writeFiles) do throw .privilege
    if !input && !f.startsWith "/" then throw .relativePath
  | .stdin | .stdout => pure ()

def resolve (ts : Catalog) (s : State) (id : ConstraintRef) : Except Error (CatalogTable × Relation) := do
  unless id.database.all (· == s.database) do throw .outside
  let [t] := ts.filter (fun t => t.matchesReference id.name id.schema) | throw .outside
  let some r := s.relations.find? (fun r => r.name == t.name && some r.schema == t.schema) | throw .outside
  return (t,r)

def selected (t : CatalogTable) (r : Relation) (opts : Options) (input hasPred : Bool)
    (requested : List Name) : Except Error (List Name) := do
  let all := t.columns.map Column.name
  let cols := if requested.isEmpty then all.filter (fun n => !r.generated.contains n) else requested
  unless cols.all all.contains do throw .column
  unless cols.Nodup do throw .duplicate
  if cols.any r.generated.contains then throw .badReference
  unless cols.all (if input then r.insertable.contains else r.selectable.contains) do throw .privilege
  if input && r.rowSecurity then throw .feature
  if !input && r.rowSecurity && requested.isEmpty && !r.generated.isEmpty then throw .outside
  if hasPred && (!r.generated.isEmpty || !all.all r.selectable.contains) then throw .outside
  if input && opts.freeze && !r.freezeEligible then throw .outside
  return cols

def forceColumns (opts : Options) (available requested : List Name) : Except Error Unit := do
  for xs in [opts.forceQuote,opts.forceNull,opts.forceNotNull] do
    unless xs.all available.contains do throw .column
    unless xs.Nodup do throw .duplicate
    unless xs.all requested.contains do throw .badReference

def projections (ns : List Name) := ns.map (fun n => Advanced.SelectItem.expression (.column none n) none)

/-- Every referenced ordinary table is drawn from this closed catalog. A
    whole-catalog grant is a sufficient condition for arbitrary nested reads. -/
def queryAccess (ts : Catalog) (s : State) (cmd : WithBody) : Bool :=
  ts.all fun t => s.relations.any fun r =>
    r.name == t.name && some r.schema == t.schema &&
    (t.columns.map Column.name).all r.selectable.contains && match cmd with
      | .query _ => true
      | .insert i => !t.matchesReference i.table i.schema ||
        ((t.columns.map Column.name).all r.insertable.contains && i.onConflict.isNone && r.generated.isEmpty)
      | .update u => !t.matchesReference u.table u.schema ||
        u.assignments.all (fun a => r.updatable.contains a.column && !r.generated.contains a.column)
      | .delete d => !t.matchesReference d.table d.schema || r.deletable

def returnsRows (cmd : WithBody) (cols : List OutputColumn) : Bool :=
  (cmd matches .query _) || !cols.isEmpty

inductive Transfer (p : Profile) (ts : Catalog) (s : State) (opts : Options) :
    CopySubject → Bool → Option Advanced.Expr → List OutputColumn → Prop where
  | relation {id : ConstraintRef} {w : Option Advanced.Expr} (target : resolve ts s id = .ok (t,r)) (cols : selected t r opts input w.isSome requested = .ok names)
      (forced : forceColumns opts (t.columns.map Column.name) names = .ok ())
      (source : SourceValid p ts [] [] (some (.table id.name none [] id.schema)) scope [])
      (filter : PredicateValidCore NoSubqueries p [] [] scope w [])
      (fields : ItemsValidCore NoSubqueries p [] [] scope (projections names) output []) :
      Transfer p ts s opts (.relation id requested) input w output
  | query (access : queryAccess ts s cmd = true) (valid : WithContract.BodyValid p ts [] [] cmd output []) (returns : returnsRows cmd output = true)
      (forced : forceColumns opts (output.map OutputColumn.name) (output.map OutputColumn.name) = .ok ()) :
      Transfer p ts s opts (.statement cmd) false none output

structure Certificate (p : Profile) (ts : Catalog) (state : Option State) (cmd : CopyCommand) where
  inventory : State
  format : Options
  columns : List OutputColumn
  supplied : state = some inventory
  environment : WellFormedEnvironment ts [] ∧ SupportedEnvironment ts [] ∧ CollationEnvironment p ts
  catalog : wellFormed ts inventory = true
  channel : endpoint inventory cmd.fromInput cmd.endpoint = .ok ()
  settings : options cmd.fromInput cmd.options = .ok format
  transfer : Transfer p ts inventory format cmd.subject cmd.fromInput cmd.predicate columns

end SQLean.CopyContract
