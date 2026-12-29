import SQLean.ClosedAlter.Checker
import SQLean.ReplicationContract.Prerequisites

namespace SQLean.ReplicationContract.PublicationTargets
open Advanced SelectContract
open Lean (Json toJson)

/-- The searched schemas may contain arbitrary relations as long as the
compact projection covers their names. Other schemas are unrestricted. -/
def Covers (tables : Catalog) (s : State) (t : TruncateTarget) :=
  ClosedAlter.Covers tables InitialCatalog.relationNames s.relations
    (·.id.schema) (·.id.name) (ClosedAlter.path t.schema s.searchPath)

theorem excludes {s : State} {cmd : ReplicationDDL} {t : TruncateTarget}
    (member : .table t cols pred ∈ objects cmd)
    (absent : ClosedAlter.Absent tables InitialCatalog.relationNames t.name)
    (complete : Covers tables s t) : ¬ Nonempty (Certificate (some s) cmd) := by
  apply noCertificate member
  intro r mem visible same
  exact absent.excludes (same ▸ complete r mem visible)

structure Missing (source : String) (cmd : ReplicationDDL) where
  target : TruncateTarget
  explicit : ∃ cols pred, .table target cols pred ∈ objects cmd
  lookup : ClosedAlter.Lookup source target.name
  impossible : ∀ s, Covers lookup.tables s target → ¬ Nonempty (Certificate (some s) cmd)

def missing? (source : String) (cmd : ReplicationDDL) : Option (Missing source cmd) :=
  (objects cmd).attach.findSome? fun item => do
    match item with
    | ⟨.table t cols pred,member⟩ =>
      guard (t.database.all DDLContract.exactName)
      let l ← ClosedAlter.lookup? source t.schema t.name
      return ⟨t,⟨cols,pred,member⟩,l,fun _ => excludes member l.absent⟩
    | _ => none

def code := "replication.missing_relation"
def conditions := [
  "The supplied standalone tables, named key indexes and PostgreSQL 16.15 stock relations cover every possible table member in the specified schema or on the effective search path, including temporary objects and partitions.",
  "Name resolution is stable without concurrent DDL or hooks. Publication existence, privileges, schema resolution and other checks can change the first SQLSTATE."]

def Missing.json {source cmd} (m : Missing source cmd) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "closed-tables"),
    ("obligations",Json.arr #[]),("missingRelation",toJson (m.target.database.toList ++ m.target.schema.toList ++ [m.target.name])),
    ("obstruction",toJson code),("conditions",toJson conditions)]
  fields.foldl (fun j pair => j.setObjVal! pair.1 pair.2) (Prerequisites.report cmd)

end SQLean.ReplicationContract.PublicationTargets
