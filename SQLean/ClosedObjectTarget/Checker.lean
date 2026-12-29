import SQLean.ClosedObjectTarget.Spec
import SQLean.ClosedAlter.Checker
import SQLean.RenameContract.Checker
import SQLean.SecurityLabelContract.Checker
import SQLean.CommentContract.PrerequisiteJson
import SQLean.ObjectPrerequisites

namespace SQLean.ClosedObjectTarget
open Advanced
open Lean (Json toJson)

structure RenameDecision (source : String) (cmd : RenameCommand) where
  schema : Option Name
  name : Name
  lookup : ClosedAlter.Lookup source name
  skipped : Bool
  proof : ∀ s, Renames.Complete lookup.tables InitialCatalog.relationNames s schema →
    if skipped then RenameContract.covered s "pg_class" name = true → RenameContract.legal s = true →
      ∃ c : RenameContract.Certificate (some s) cmd, c.after = RenameContract.project s
    else ¬ Nonempty (RenameContract.Certificate (some s) cmd)

/-- Even a guarded policy rename requires a table. Qualified IF EXISTS
on a relation needs separate evidence about access to its schema. -/
def rename? (source : String) (cmd : RenameCommand) : Option (RenameDecision source cmd) := do
  match h : cmd with
  | .rename (.relation _ false ⟨n,ns,none,_⟩ _) _ =>
    let l ← ClosedAlter.lookup? source ns n
    return ⟨ns,n,l,false,fun _ all => by rw [h]; exact RenameContract.missingRelation (Renames.absent l.absent all)⟩
  | .rename (.relation _ true ⟨n,none,none,_⟩ _) fresh =>
    let l ← ClosedAlter.lookup? source none n
    if ok : !fresh.isEmpty && fresh.utf8ByteSize ≤ 63 then
      return ⟨none,n,l,true,fun _ all closed wf => by rw [h]; exact Renames.skipped l.absent all closed wf ok⟩
    none
  | .rename (.attached _ _ [n] _) _ =>
    let l ← ClosedAlter.lookup? source none n
    return ⟨none,n,l,false,fun _ all => by rw [h]; exact RenameContract.missingParent (Renames.absent l.absent all)⟩
  | .rename (.attached _ _ [k,n] _) _ =>
    let l ← ClosedAlter.lookup? source (some k) n
    return ⟨some k,n,l,false,fun _ all => by rw [h]; exact RenameContract.missingParent (Renames.absent l.absent all)⟩
  | _ => none

structure LabelMiss (source : String) (cmd : SecurityLabel) where
  schema : Option Name
  name : Name
  lookup : ClosedAlter.Lookup source name
  proof : ∀ s, Labels.Complete lookup.tables InitialCatalog.relationNames s schema →
    ¬ Nonempty (SecurityLabelContract.Certificate (some s) cmd)

open SecurityLabelContract in
def label? (source : String) (cmd : SecurityLabel) : Option (LabelMiss source cmd) := do
  match h : cmd.target with
  | .named kind path =>
    if cls : catalogOf kind = "pg_class" then
      match parent : (if kind == .column then path.dropLast else path) with
      | [n] =>
        let l ← ClosedAlter.lookup? source none n
        return ⟨none,n,l,fun _ all => missingRelation (ns := none) (n := n) h cls parent (Labels.absent l.absent all)⟩
      | [k,n] =>
        let l ← ClosedAlter.lookup? source (some k) n
        return ⟨some k,n,l,fun _ all => missingRelation (ns := some k) (n := n) h cls parent (Labels.absent l.absent all)⟩
      | _ => none
    else none
  | _ => none

def conditions := [
  "The supplied tables, named key indexes and stock relations cover all pg_class targets in the requested schema or on the effective search path, including temporary objects.",
  "Ordinary PostgreSQL 16.15 autocommit lookup with stable names and no hooks. A missing target precludes a write. Schema access or provider selection can determine the first SQLSTATE."]

private def report (base : Json) (target : List Name) (failure : Option String) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson (if failure.isSome then "invalid" else "valid")),
    ("resolution",toJson "closed-relations"), ("obligations",Json.arr #[]),
    ("missingRelation",toJson target), ("obstruction",toJson failure), ("conditions",toJson conditions)]
  fields.foldl (fun j p => j.setObjVal! p.1 p.2) base

def RenameDecision.json (r : RenameDecision source cmd) (slot : RenameContract.Slot) : Json :=
  report (RenameContract.slotRequirements cmd slot) (r.schema.toList ++ [r.name])
    (if r.skipped then none else some "rename.missing_relation")

def LabelMiss.json (r : LabelMiss source cmd) : Json :=
  report (SecurityLabelContract.requirements cmd) (r.schema.toList ++ [r.name])
    (some "security_label.missing_relation")

structure CommentMiss (source : String) (cmd : CommentOn) where
  details : CommentContract.Prerequisites.Report source cmd
  lookup : ClosedAlter.Lookup source details.ref.name
  proof : ∀ schema roles s, Comments.Complete lookup.tables InitialCatalog.relationNames s details.ref →
    ¬ Nonempty (CommentContract.Certificate schema roles (some s) cmd)

open CommentContract in
def comment? {source : String} {cmd : CommentOn} (r : Prerequisites.Report source cmd) :
    Option (CommentMiss source cmd) := do
  guard r.ref.database.isNone
  if cls : classOf cmd.kind = .pgClass then
    let l ← ClosedAlter.lookup? source r.ref.schema r.ref.name
    return ⟨r,l,fun _ _ _ => Comments.impossible r.parsed cls l.absent⟩
  none

def CommentMiss.json (r : CommentMiss source cmd) : Json :=
  report r.details.json (r.details.ref.schema.toList ++ [r.details.ref.name]) (some "comment.missing_relation")

structure ParentMiss (source : String) (cmd : CatalogObjectCommand) where
  schema : Option Name
  name : Name
  lookup : ClosedAlter.Lookup source name
  proof : ∀ s : CatalogObjectContract.State,
    Renames.Complete lookup.tables InitialCatalog.relationNames s.inventory schema →
      ¬ Nonempty (CatalogObjectContract.Certificate (some s) cmd)

open CatalogObjectContract in
def parent? (source : String) (cmd : CatalogObjectCommand) : Option (ParentMiss source cmd) := do
  match h : cmd with
  | .comment ref _ =>
    match parent : commentParent? ref with
    | some [n] =>
      let l ← ClosedAlter.lookup? source none n
      return ⟨none,n,l,fun _ all => by
        rw [h]; exact missingCommentParent parent (Renames.absent l.absent all)⟩
    | some [k,n] =>
      let l ← ClosedAlter.lookup? source (some k) n
      return ⟨some k,n,l,fun _ all => by
        rw [h]; exact missingCommentParent parent (Renames.absent l.absent all)⟩
    | _ => none
  | _ => none

def ParentMiss.json (r : ParentMiss source cmd) (details : ObjectPrerequisites.AddressReport source cmd) : Json :=
  report details.json (r.schema.toList ++ [r.name]) (some "object_address.missing_relation")

end SQLean.ClosedObjectTarget
