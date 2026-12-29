import SQLean.InitialCatalog.Access
import SQLean.InitialCatalog.Administration
import SQLean.InitialCatalog.CreateTable
import SQLean.InitialCatalog.Definitions
import Lean.Data.Json

/-! Protection of stock catalog relations under explicit bootstrap assumptions.
The sequence OWNED BY rule checks the relation kind before the equal-namespace
requirement, independently of the DDL protection flag. -/
namespace SQLean.InitialCatalog.SystemProtection
open Advanced
open Lean (Json toJson)

def conditions : List String :=
  ["PostgreSQL 16.15 in postgres as bootstrap superuser sqlean_test. The search path is pg_catalog, public, with fresh public and temporary namespaces, stock pg_class objects and descriptors, and allow_system_table_mods off.",
   "Sequences are created in public. The system relations belong to the bootstrap superuser. No extensions, event triggers or concurrent catalog edits intervene."]

def relevant (stmt : Advanced.Statement) : Bool :=
  stmt matches .alterTable .. | .relationSettings _ | .relationAlteration _ | .createIndex _ |
    .createTrigger _ | .rule _ | .rowPolicy _ | .sequenceDDL _

inductive Issue where
  | protectedHeap (name : Name)
  | ownerIndex (name : Name)
  | ownerNamespace (name : Name)

def Issue.code : Issue → String
  | .protectedHeap _ => "42501"
  | .ownerIndex _ => "42809"
  | .ownerNamespace _ => "55000"

def Issue.target : Issue → Name
  | .protectedHeap n | .ownerIndex n | .ownerNamespace n => n

private def target? : Advanced.Statement → Option Name
  | .alterTable n _ => some n
  | .relationSettings c => some c.relation.name
  | .relationAlteration ⟨.table,.relation _ _ ⟨path,[]⟩ _⟩ => path.getLast?
  | .createIndex c => do
    let [key] := c.keys | none
    let attrs ← Access.stockColumns.lookup c.table
    guard (attrs.contains key.name && c.name.all TableNamespace.idOK)
    return c.table
  | .createTrigger t => some t.relation.name
  | .rule r => some r.relation.name
  | _ => none

private def owner? (cmd : SequenceDDL) : Option Issue := do
  guard (cmd.create && cmd.persistence == .permanent && cmd.target.schema.all (· == "public"))
  let [.owned (some ref)] := cmd.options | none
  guard (ref.table.schema.all (· == "pg_catalog"))
  let n := ref.table.name
  let some (.reject code _) := Definitions.decide? (Definitions.sequence cmd) | none
  if code == "42809" && Administration.indexes.contains n then return .ownerIndex n
  guard (code == "55000" && Administration.heaps.contains n)
  return .ownerNamespace n

private def resolve? (stmt : Advanced.Statement) : Option Issue := do
  match stmt with
  | .sequenceDDL cmd => owner? cmd
  | .rowPolicy p =>
    let some (.reject code _) := Access.decide? stmt | none
    guard (code == "42501" && Administration.heaps.contains p.table)
    return .protectedHeap p.table
  | _ =>
    let n ← target? stmt
    let _ ← CreateTable.protectedCatalog? (tableNamespace false) Administration.heaps stmt
    return .protectedHeap n

structure Certificate (stmt : Advanced.Statement) where
  issue : Issue
  derived : resolve? stmt = some issue

def check? (stmt : Advanced.Statement) : Option (Certificate stmt) :=
  match h : resolve? stmt with
  | none => none
  | some issue => some ⟨issue,h⟩

theorem unique {stmt : Advanced.Statement} (a b : Certificate stmt) :
    a.issue = b.issue :=
  Option.some.inj (a.derived.symm.trans b.derived)

def Certificate.json {stmt : Advanced.Statement} (c : Certificate stmt) (prior : Json) : Json :=
  Json.mkObj [("schema",toJson "pg_catalog"),("name",toJson c.issue.target),
    ("relkind",toJson (if c.issue matches .ownerIndex _ then "i" else "r")),
    ("sqlstate",toJson c.issue.code),("priorDiagnostic",prior)]

end SQLean.InitialCatalog.SystemProtection
