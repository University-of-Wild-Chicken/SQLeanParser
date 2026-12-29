import SQLean.PLpgSQL.TriggerSite
import SQLean.PLpgSQL.TemporaryPlan

/-! Shared evidence for a concrete, enabled pg_trigger row. A statement
binding has distinct event bits from a row binding. A registration for
INSERT OR UPDATE must match the event actually being fired. -/
namespace SQLean.PLpgSQL.TriggerCommand
open Advanced SelectContract
open Lean (Json toJson)

abbrev Site := RoutineContract.TriggerSite

def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.arguments.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.properties.isEmpty && RoutineContract.triggerKind? r == some .data

def oid (n : Nat) : Bool := 0 < n && n < 4294967296

def rowEvent (s : Site) : Bool :=
  s.rowLevel && s.timing == "before" && ["insert","update"].contains s.operation

def activeBits (s : Site) : List Nat :=
  if rowEvent s then [if s.operation == "insert" then 7 else 19,23]
  else if s.operation == "insert" && s.timing == "after" && !s.rowLevel then [4]
  else []

def clean (t : CatalogTable) : Bool :=
  t.schema == some "public" && t.exposeUnqualified && TemporaryPlan.nameOK t.name &&
    t.columnCollations.isEmpty && t.keys.isEmpty && t.namedKeys.isEmpty &&
    !t.columns.isEmpty && t.columns.length ≤ 64 && (t.columns.map Column.name).Nodup &&
    t.columns.all fun c => DDLContract.userColumn c.name && c.nullable == some true &&
      c.defaultValue.isNone && !c.primaryKey && !c.unique

def integers (t : CatalogTable) : Bool :=
  clean t && t.columns.all fun c => c.type == ⟨.int,[]⟩

structure Snapshot where
  binding : TriggerSite.Binding
  data : Json

def decode? (r : Routine) (catalog : Catalog) (site : Site) (doc : Json) (key : String) :
    Option Snapshot := do
  guard (header r && site.valid && site.schema == "public" && site.oldTable.isNone &&
    site.newTable.isNone && catalog.all clean && (catalog.map CatalogTable.name).Nodup)
  let base := Json.mkObj [("tables",← (doc.getObjVal? "tables").toOption),
    ("triggerInvocation",← (doc.getObjVal? "triggerInvocation").toOption)]
  let j ← (doc.getObjVal? "triggerBinding").toOption
  let b : TriggerSite.Binding := ⟨← (j.getObjValAs? Nat "triggerOid").toOption,
    ← (j.getObjValAs? Nat "relationOid").toOption, ← (j.getObjValAs? Nat "functionOid").toOption,
    ← (j.getObjValAs? String "triggerName").toOption,[]⟩
  let bits ← (j.getObjValAs? Nat "typeBits").toOption
  guard (b.valid && (activeBits site).contains bits &&
    j == (b.record r site).setObjVal! "typeBits" (toJson bits))
  let data ← (doc.getObjVal? key).toOption
  let bound := (base.setObjVal! "triggerBinding" j).setObjVal! "triggerDepth" (toJson 1)
  guard (TriggerSite.tableInput catalog base site && doc == bound.setObjVal! key data)
  return ⟨b,data⟩

structure Firing (r : Routine) (catalog : Catalog) (site : Site) (doc : Json) (key : String) where
  snapshot : Snapshot
  context : Context
  typed : RoutineContract.triggerContext? r catalog site = some context
  installed : decode? r catalog site doc key = some snapshot

def bind? (r : Routine) (catalog : Catalog) (site : Site) (doc : Json) (key : String) :
    Option (Firing r catalog site doc key) := do
  let _ ← (checkEnvironment .basicV37 catalog (RoutineContract.parameters r)).toOption
  match typed : RoutineContract.triggerContext? r catalog site, bound : decode? r catalog site doc key with
  | some ctx,some snap => return ⟨snap,ctx,typed,bound⟩
  | _,_ => none

def conditions := [
  "One PostgreSQL 16.15 trigger firing at depth one on the supplied ordinary public heap. The enabled binding has no arguments, WHEN filter or transition tables.",
  "The visible catalog is complete for these names, with implicit pg_catalog then public, no temporary objects, stock types, casts, operators and privileges, and no interfering triggers, hooks, concurrent changes or resource errors."]

def pending (kind : String) (assumptions needs : List String) (extra : List (String × Json)) : Json :=
  Json.mkObj ([("kind",toJson kind),("stage","trigger-firing"),("conditions",toJson assumptions),
    ("obligations",toJson ("Supply tables, triggerInvocation, triggerBinding and triggerDepth 1." :: needs))] ++ extra)

def issue (code msg : String) : Diagnostic := ⟨"postgresql." ++ code,msg⟩

end SQLean.PLpgSQL.TriggerCommand
