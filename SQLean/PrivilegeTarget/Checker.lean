import SQLean.PrivilegeTarget.Spec
import SQLean.PrivilegePrerequisites
import SQLean.ClosedAlter.Checker

namespace SQLean.PrivilegeTarget
open Advanced SelectContract PrivilegeContract
open Lean (Json toJson)

structure Missing (source : String) (cmd : ObjectPrivileges) where
  ref : ConstraintRef
  lookup : ClosedAlter.Lookup source ref.name
  required : Required cmd ref
  excludes : ∀ s, Covers lookup.tables InitialCatalog.relationNames s ref →
    ¬ Nonempty (Certificate (some s) cmd)

def missing? (source : String) (cmd : ObjectPrivileges) : Option (Missing source cmd) := do
  match targets : cmd.targets with
  | .inSchemas .. => none
  | .objects k refs =>
    if rel : k = .table ∨ k = .sequence then
      refs.attach.findSome? fun ⟨ref,mem⟩ => do
        guard ref.database.isNone
        let lookup ← ClosedAlter.lookup? source ref.schema ref.name
        have need : Required cmd ref := ⟨k,refs,targets,rel,mem⟩
        return ⟨ref,lookup,need,fun _ complete => excludes lookup.absent complete need⟩
    else none

def conditions := [
  "The supplied tables, named key indexes and PostgreSQL 16.15 stock relations cover every relation visible to this lookup in the requested schema or effective search path. This includes views, foreign tables, sequences and temporary objects.",
  "Names remain stable without intervening DDL or hooks. Grantor, grantee, schema and other target errors can determine the first SQLSTATE."]

def Missing.json (m : Missing source cmd) (report : PrivilegePrerequisites.ObjectReport source cmd) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "closed-relations"),
    ("conditions",toJson conditions),("obligations",Json.arr #[]),
    ("obstruction",toJson "acl.missing_relation"),
    ("missingRelation",toJson (m.ref.schema.toList ++ [m.ref.name]))]
  fields.foldl (fun r p => r.setObjVal! p.1 p.2) report.json

end SQLean.PrivilegeTarget
