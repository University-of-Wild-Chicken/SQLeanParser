import SQLean.RuleContract.Checker
import SQLean.RuleContract.Prerequisites
import SQLean.InitialCatalog.FunctionInventory
import SQLean.PgCatalogContract.StockFields
import SQLean.ConversionContract.Spec
import SQLean.TableNamespace

/-! Standalone UPDATE rules on pg_catalog.pg_settings. The installed
view's OID is above FirstUnpinnedObjectId, so ownership, rather than
the pg_catalog namespace alone, governs installation. -/
namespace SQLean.InitialCatalog.SettingsRule
open Advanced SelectContract
open ConversionContract (Lookup)
open Lean (Json toJson)

deriving instance DecidableEq for RuleContract.Target

def relationOid : Nat := 12104

def target : RuleContract.Target :=
  ⟨"pg_catalog","pg_settings","v",true,relationOid < 12000,false⟩

def state : RuleContract.State :=
  let rule := fun n e i p =>
    RuleContract.Entry.mk target.schema target.name n e i p "O"
  ⟨"postgres",["pg_catalog","public"],["pg_catalog","public"],[target],
    [rule "_RETURN" "SELECT" true false, rule "pg_settings_n" "UPDATE" true false,
     rule "pg_settings_u" "UPDATE" false true]⟩

def columns : List OutputColumn :=
  let fields := SystemRelations.descriptors.find? fun d => d.name == target.name && d.kind == target.kind
  fields.toList.flatMap fun d => d.fields.map fun f => ⟨f.name,⟨f.base,f.nullable⟩,f.collation⟩

private def covered (b : Bool) : Lookup Unit := unless b do throw .outside

private def field (scope : SelectContract.Scope) (x : Advanced.Expr) : Lookup OutputColumn := do
  let .column (some q) n none := x | throw .outside
  covered (RuleContract.allows .update q && TableNamespace.idOK n)
  let some col := (scope.columns (some q)).find? (·.name == n) | throw (.sql "42703")
  return col

/-- The qualification runs in the two transition rows. Both operands
must have the same supported type and a consistent collation. -/
private def equality (expr : Advanced.Expr) : Lookup Nat := do
  let .binary .eq l r := expr | throw .outside
  let scope := RuleContract.rowScope .update columns
  let a ← field scope l
  let b ← field scope r
  covered (a.type.base == b.type.base && a.collation == b.collation)
  match a.type.base with
  | .text => return 98
  | .int32 => return 96
  | .bool => return 91
  | _ => throw .outside

structure Call where
  oid : Nat
  isLocal : Bool
  output : OutputColumn

/-- This action is a scalar SELECT. It type checks the boolean input
at registration time without making any change to session settings. -/
private def action (a : RuleAction WithBody MutationTree) : Lookup Call := do
  let .statement (.query q) := a | throw .outside
  let .select s := q.body | throw .outside
  covered (q == ({body := q.body} : Advanced.Query) && s == ({items := s.items} : Advanced.Select))
  let [.expression (.call fn [k,v,b]) alias] := s.items | throw .outside
  covered ((fn == ["set_config"] || fn == ["pg_catalog","set_config"]) &&
    alias.all TableNamespace.idOK)
  let scope := RuleContract.actionScope .update columns
  let key ← field scope k
  let value ← field scope v
  covered (key.type.base == .text && value.type.base == .text)
  let some entry := FunctionInventory.signatures.find? (·.name == "set_config") | throw .outside
  covered (entry.inputs == [25,25,16] && entry.result == 25 && !entry.returnsSet)
  let flag ← match b with
    | .literal (.bool x) => pure x
    | .literal (.text raw) => do
      covered (raw.toList.all (fun c => c != '\u0000' && c.toNat < 128))
      let some x := LiteralInput.booleanValue raw | throw (.sql "22P02")
      pure x
    | _ => throw .outside
  return ⟨entry.oid,flag,⟨alias.getD entry.name,⟨.text,true⟩,some .databaseDefault⟩⟩

structure Analysis where
  operatorOid : Option Nat
  calls : List Call

def analyze (c : RuleContract.Definition) : Lookup Analysis := do
  let op ← c.predicate.mapM equality
  return ⟨op,← c.actions.mapM action⟩

def install (c : RuleContract.Definition) (a : Analysis) :=
  RuleContract.install state target c columns (a.calls.map fun x => [x.output])

inductive Result (c : RuleContract.Definition)
  | invalid (code : String) (early : analyze c = .error (.sql code))
  | duplicate (a : Analysis) (typed : analyze c = .ok a)
      (conflict : install c a = .error .duplicate)
  | success (a : Analysis) (typed : analyze c = .ok a) (rows : List RuleContract.Entry)
      (installed : install c a = .ok rows)

structure Certificate (c : RuleContract.Definition) where
  event : c.event = .update
  bound : RuleContract.resolve state c.relation = some target
  result : Result c

theorem installed_admissible {c : RuleContract.Definition} {a : Analysis}
    {rows : List RuleContract.Entry} (h : install c a = .ok rows) :
    RuleContract.admissible c = true := RuleContract.installed h

theorem duplicate_excludes {c : RuleContract.Definition} {a b : Analysis}
    (typed : analyze c = .ok a) (conflict : install c a = .error .duplicate)
    (other : analyze c = .ok b) (rows : List RuleContract.Entry) : install c b ≠ .ok rows := by
  have eq := Except.ok.inj (typed.symm.trans other)
  subst b
  rw [conflict]
  exact fun e => nomatch e

def check? (c : RuleContract.Definition) : Option (Certificate c) := do
  if event : c.event = .update then
    guard (TableNamespace.idOK c.name && c.name != "_RETURN" && columns.length == 17)
    if bound : RuleContract.resolve state c.relation = some target then
      match h : analyze c with
      | .error .outside => none
      | .error (.sql code) => return ⟨event,bound,.invalid code h⟩
      | .ok a =>
        match hi : install c a with
        | .error .duplicate => return ⟨event,bound,.duplicate a h hi⟩
        | .ok rows => return ⟨event,bound,.success a h rows hi⟩
        | .error _ => none
    else none
  else none

def Certificate.issue (cert : Certificate c) : Option String :=
  match cert.result with
  | .invalid code _ => some code
  | .duplicate .. => some "42710"
  | .success .. => none

def Certificate.conditions (_ : Certificate c) : List String :=
  ["Independent CREATE RULE in PostgreSQL 16.15 immediately after initdb, as bootstrap superuser. Empty public schema and no temporary objects. Effective search path pg_catalog, public.",
   "Stock pg_settings descriptor, rules, text equality and set_config signature. No concurrent changes, dependencies blocking installation or event triggers. Rule expansion and execution are external."]

def Certificate.json (cert : Certificate c) : Json :=
  let details := match cert.result with
    | .invalid .. => Json.null
    | .duplicate a .. | .success a .. => Json.mkObj [
        ("operatorOid",toJson a.operatorOid),
        ("calls",toJson (a.calls.map fun x => Json.mkObj [
          ("oid",toJson x.oid), ("isLocal",toJson x.isLocal), ("output",toJson x.output.name)]))]
  let rows := match cert.result with
    | .success _ _ after _ => after
    | _ => state.rules
  Json.mkObj [("relationOid",toJson relationOid), ("name",toJson c.name),
    ("target",toJson target), ("analysis",details), ("before",toJson state.rules),
    ("after",toJson rows), ("sqlstate",toJson cert.issue)]

end SQLean.InitialCatalog.SettingsRule
