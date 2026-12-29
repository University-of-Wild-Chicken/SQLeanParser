import SQLean.PLpgSQL.TriggerCommand

/-! ADD PRIMARY KEY and CREATE INDEX inside a BEFORE row trigger.
A lookup of the active heap fails before the index column is bound.
For a different idle heap, check only the column projection relevant
to the command. Non-unique indexes accept repeated and NULL values. -/
namespace SQLean.PLpgSQL.TriggerDDL
open Advanced SelectContract TriggerCommand
open Lean (Json toJson FromJson ToJson)

structure Plan where
  primary : Bool
  table : Name
  column : Name
  deriving BEq, DecidableEq

def Plan.kind (p : Plan) : String := if p.primary then "primary-key" else "index"

def Plan.indexName (p : Plan) : Name :=
  if p.primary then p.table ++ "_pkey" else p.table ++ "_" ++ p.column ++ "_idx"

def Plan.command (p : Plan) : PLSQLStatement :=
  if p.primary then .key ⟨⟨none,p.table⟩,none,.primaryKey [p.column]⟩
  else .index ⟨false,false,false,none,none,p.table,false,none,[{name := p.column}],[],none⟩

def Plan.body (p : Plan) : PLProgram :=
  .sqlStatement p.command (.returnValue (.column none "new" none) .done)

def project? (r : Routine) : Option Plan := do
  guard (header r)
  let .plpgsql (.sqlStatement stmt _) := r.body | none
  let p ← match stmt with
    | .key ⟨t,_,.primaryKey [c]⟩ => some (Plan.mk true t.name c)
    | .index ix => do
      let [c] := ix.keys | none
      return ⟨false,ix.table,c.name⟩
    | _ => none
  guard (TemporaryPlan.nameOK p.table && TemporaryPlan.nameOK p.column &&
    DDLContract.userColumn p.column && p.indexName.utf8ByteSize ≤ 63)
  return p

structure Open (r : Routine) where
  plan : Plan
  shape : project? r = some plan
  exactBody : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match h : project? r with
  | none => none
  | some p =>
    if body : (r.body == .plpgsql p.body) = true then return ⟨p,h,body⟩
    none

structure Lookup where
  complete : Bool
  target : Name
  relationOid : Option Nat
  keyValues : List (Option Int)
  deriving FromJson, ToJson

inductive Target where
  | missing
  | active
  | noColumn
  | idle (values : List (Option Int))
  deriving DecidableEq, BEq

def resolve? (p : Plan) (s : Site) (tables : Catalog) (snap : Snapshot) : Option Target := do
  guard (rowEvent s && tables.all integers && !tables.any (·.name == p.indexName))
  let snapshot : Lookup ← (Lean.fromJson? snap.data).toOption
  guard (snapshot.complete && snapshot.target == p.table && snap.data == toJson snapshot)
  let empty := snapshot.keyValues.isEmpty
  let others := tables.filter (·.name != s.table)
  if p.table == s.table then
    guard (others.isEmpty && snapshot.relationOid == some snap.binding.relationOid && empty)
    return .active
  let some id := snapshot.relationOid | do
    guard (others.isEmpty && empty)
    return .missing
  let [t] := others | none
  guard (oid id && id != snap.binding.relationOid && t.name == p.table)
  if !t.columns.any (·.name == p.column) then
    guard empty
    return .noColumn
  guard (snapshot.keyValues.length ≤ 256 &&
    snapshot.keyValues.all (fun x => x.all fun n => -2147483648 ≤ n && n ≤ 2147483647))
  return .idle snapshot.keyValues

def duplicates (xs : List (Option Int)) : Bool :=
  decide (¬ (xs.filterMap id).Nodup)

def error (p : Plan) : Target → Option String
  | .missing => some "42P01"
  | .active => some "55006"
  | .noColumn => some "42703"
  | .idle xs =>
    if !p.primary then none
    else if duplicates xs then some "23505"
    else if xs.contains none then some "23502"
    else none

theorem index_accepts (t c : Name) (xs : List (Option Int)) :
    error ⟨false,t,c⟩ (.idle xs) = none := rfl

theorem primary_accepts (t c : Name) (xs : List (Option Int)) :
    error ⟨true,t,c⟩ (.idle xs) = none ↔ (xs.filterMap id).Nodup ∧ none ∉ xs := by
  simp [error,duplicates]
  split <;> simp_all

theorem active_first (p : Plan) : error p .active = some "55006" := rfl

structure Entry (r : Routine) (cat : Catalog) (site : Site) (doc : Json) where
  program : Open r
  firing : Firing r cat site doc "triggerDDL"
  target : Target
  lookup : resolve? program.plan site cat firing.snapshot = some target

def check? (w : Open r) (cat : Catalog) (site : Site) (doc : Json) :
    Option (Entry r cat site doc) := do
  let f ← bind? r cat site doc "triggerDDL"
  match h : resolve? w.plan site cat f.snapshot with
  | none => none
  | some target => return ⟨w,f,target,h⟩

def conditions := TriggerCommand.conditions ++ [
  "The firing relation is active. Any other target is an idle, owned, nonpartitioned heap with no existing keys, indexes, constraints, pending events or name conflicts. The supplied key projection covers all rows when reached.",
  "The command uses the stock int4 btree. The result describes this command and the trigger return before later statement processing."]

def Open.report (w : Open r) := pending "trigger-ddl" conditions
  ["Supply a BEFORE row firing and a complete triggerDDL lookup with the reached key values."]
  [("command",toJson w.plan.kind),("table",toJson w.plan.table),("column",toJson w.plan.column)]

def Entry.issue (e : Entry r cat site doc) :=
  (error e.program.plan e.target).map fun c => TriggerCommand.issue c "The reached DDL command fails inside the trigger"

def Entry.report (e : Entry r cat site doc) :=
  let p := e.program.plan
  let fields : List (String × Json) := match error p e.target with
    | some c => [("sqlstate",toJson c)]
    | none => [("index",toJson p.indexName),("unique",toJson p.primary),
      ("setsNotNull",toJson p.primary),("returned","new")]
  Json.mkObj ([("triggerOid",toJson e.firing.snapshot.binding.triggerOid),("command",toJson p.kind),
    ("table",toJson p.table),("column",toJson p.column)] ++ fields)

end SQLean.PLpgSQL.TriggerDDL
