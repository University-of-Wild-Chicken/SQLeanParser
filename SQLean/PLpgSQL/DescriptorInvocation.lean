import SQLean.PLpgSQL.TriggerSite

/-! A conditional invocation after installing a trigger function in its
declared namespace. Synthesize one ordinary row descriptor from the NEW
assignments, then check the original program against that descriptor. -/
namespace SQLean.PLpgSQL.DescriptorInvocation
open Advanced
open Lean (Json toJson)

def site : RoutineContract.TriggerSite :=
  {schema := "public", table := "probe", operation := "insert", timing := "before", rowLevel := true}

def columns (q : TriggerSite.Projection r) : List Advanced.Column :=
  (q.demands.flatMap fun d =>
    (d.target :: d.reads).map fun n =>
      ({name := n, type := ⟨if d.family == .integer then .int else .text, []⟩,
        nullable := some true} : Advanced.Column)).eraseDups

def catalog (q : TriggerSite.Projection r) : Catalog :=
  [{schema := some site.schema, name := site.table, columns := columns q}]

def environment (q : TriggerSite.Projection r) : Json :=
  let fields := (columns q).map fun c => Json.mkObj [
    ("name",toJson c.name),("type",toJson (if c.type.name == .int then "integer" else "text")),
    ("nullable",toJson true)]
  let table := Json.mkObj [("schema",site.schema),("name",site.table),
    ("exposeUnqualified",toJson true),("columns",toJson fields)]
  let firing := Json.mkObj [("schema",site.schema),("table",site.table),
    ("operation",site.operation),("timing",site.timing),("rowLevel",toJson site.rowLevel)]
  Json.mkObj [("tables",toJson [table]),("triggerInvocation",firing)]

structure Certificate (r : Routine) where
  projection : TriggerSite.Projection r
  decoded : TriggerSite.tableInput (catalog projection) (environment projection) site = true
  typed : RoutineContract.TriggerCertificate .basicV37 (catalog projection) r site
  fields : projection.demands.all (TriggerSite.realizes typed.context) = true

/-- Compilation and every writable target and read follow from the same site. -/
theorem Certificate.replay (c : Certificate r) :
    Compiled .basicV37 c.typed.context c.typed.context.entryLocals c.projection.block ∧
    ∀ d ∈ c.projection.demands, TriggerSite.realizes c.typed.context d = true :=
  c.projection.replay c.typed c.fields

def check? (r : Routine) (pending : Json) : Option (Certificate r) := do
  let q ← TriggerSite.projection? r
  guard (pending == q.report && (columns q).length ≤ 32)
  if decoded : TriggerSite.tableInput (catalog q) (environment q) site = true then
    let typed ← (RoutineContract.checkTrigger .basicV37 (catalog q) r site).toOption
    if fields : q.demands.all (TriggerSite.realizes typed.context) = true then
      return ⟨q,decoded,typed,fields⟩
    else none
  else none

def Certificate.conditions (c : Certificate r) : List String := [
  "Assume this routine is installed in schema " ++ (toJson (r.schema.getD "public")).compress ++
    " with stock PostgreSQL 16.15 settings, operators and casts.",
  "Fire BEFORE INSERT FOR EACH ROW on a fresh public.probe, with no trigger arguments, other triggers or transition tables. Use exactly the displayed nullable columns " ++
    (environment c.projection).compress ++ ".",
  "The descriptor checks static typing and RETURN. Row values, size limits, arithmetic overflow and execution effects remain external."]

def Certificate.report (c : Certificate r) : Json :=
  Json.mkObj [("schema",toJson (r.schema.getD "public")),("routine",toJson r.name),
    ("environment",environment c.projection)]

end SQLean.PLpgSQL.DescriptorInvocation
