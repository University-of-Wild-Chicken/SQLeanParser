import SQLean.SuppliedRowWrapper
import SQLean.ExplainContract

/-! A range function may see a whole row from an earlier FROM item even
without an explicit LATERAL marker. Certify a scalar field projection
or a one-column SQL wrapper over the same projection. -/
namespace SQLean.SuppliedLateralProjection
open Advanced SelectContract RoutineContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-lateral-projection-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The supplied SQL functions are installed with these exact signatures and bodies. The public tables have the supplied names, types and field order. No temporary objects, inheritance, policies or concurrent changes affect lookup.",
  "The caller can read the table and execute the functions. The descriptor does not predict physical plans or row order."]

/-- A projected value is nullable even for a one-column RETURNS TABLE.
The explicit result alias hides the declared field name in the caller. -/
structure Scan where
  table : Name
  callee : Name
  alias : Name
  column : Name
  lateral : Bool

def scan? (q : Advanced.Query) : Option Scan := do
  let ⟨.select ⟨[.expression (.column none target none) none],
    some (.join .cross (.table table none [] none)
      (.rangeFunction (.call [callee] [.column none actual none]) (some label) [col] lateral false)
      .comma),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (table == actual && col == target && label != table && col != table &&
    [table,label,col,callee].all exactIdentifier && !InitialCatalog.catalogNames.contains table)
  return ⟨table,callee,label,col,lateral⟩

/-- Pick the only scalar helper by its stored syntax. The other definitions
are checked below, including the wrappers that the outer query does not
call. Keep the original definition text for the existing body checker. -/
structure Inventory where
  definitions : List Routine
  reduced : String
  context : SuppliedRowWrapper.Context
  installed : SuppliedRowWrapper.context? reduced = some context
  row : CompositeArguments.Row
  input : CompositeArguments.resolveRow? false context.tables context.argument = some row
  declared : context.projection.projected.target = .int64
  field : (projectedType context.projection.projected.type).base = .int64
  unique : (definitions.map Routine.name).Nodup

def inventory? (schema : String) : Option Inventory := do
  let doc ← (Json.parse schema).toOption
  let fields ← doc.getObj?.toOption
  guard (fields.size == 2 && fields.contains "tables" && fields.contains "routineRegistry")
  let some (reg,defs) ← (CallContract.decodeState schema).toOption | none
  guard (reg.searchPath == ["public"] && reg.dropConditions.isNone && defs.length ≤ 3 &&
    reg.definitions.length == defs.length && reg.definitions.all (fun r =>
      r.schema == some "public" && !r.replace && r.properties == [.volatility "immutable"] &&
      exactIdentifier r.name && !InitialCatalog.routineNames.contains r.name &&
      !InitialCatalog.catalogNames.contains r.name))
  let [(r,sql)] := (reg.definitions.zip defs).filter (fun p => p.1.result matches .scalar _) | none
  let tables ← (doc.getObjVal? "tables").toOption
  let source := (Json.mkObj [("tables",tables),("routineRegistry",Json.mkObj [
    ("searchPath",toJson reg.searchPath),("definitions",toJson [sql])])]).compress
  match installed : SuppliedRowWrapper.context? source with
  | some ctx =>
    guard (ctx.helper == r && reg.definitions.all (fun f => !ctx.tables.any (·.name == f.name)))
    match lookup : CompositeArguments.resolveRow? false ctx.tables ctx.argument with
    | some row =>
      if h : ctx.projection.projected.target = .int64 ∧
          (projectedType ctx.projection.projected.type).base = .int64 ∧
          (reg.definitions.map Routine.name).Nodup then
        return ⟨reg.definitions,source,ctx,installed,row,lookup,h.1,h.2.1,h.2.2⟩
      none
    | none => none
  | none => none

inductive Body (i : Inventory) (r : Routine) : Prop where
  | direct (stored : (i.context.helper == r) = true)
  | wrapper (cert : SuppliedRowWrapper.Certificate i.reduced r)
      (same : cert.row = i.row)

def checked? (i : Inventory) (r : Routine) : Option (PLift (Body i r)) := do
  if direct : (i.context.helper == r) = true then return ⟨.direct direct⟩
  let c ← SuppliedRowWrapper.check? i.reduced r
  if same : c.row = i.row then return ⟨.wrapper c same⟩
  none

private def checkAll (i : Inventory) :
    (rs : List Routine) → Option (PLift (∀ r ∈ rs, Body i r))
  | [] => some ⟨by simp⟩
  | r::rs => do
    let head ← checked? i r
    let tail ← checkAll i rs
    return ⟨by
      intro f member
      rcases List.mem_cons.mp member with e | later
      · exact e.symm ▸ head.down
      · exact tail.down f later⟩

/-- A column takes precedence over a bare whole-row reference. The left
table must not supply either the range argument or the output alias. -/
structure Certificate (schema : String) (q : Advanced.Query) where
  inventory : Inventory
  supplied : inventory? schema = some inventory
  bodies : ∀ f ∈ inventory.definitions, Body inventory f
  scan : Scan
  parsed : scan? q = some scan
  table : inventory.row.identity.name = scan.table
  visible : (inventory.context.tables.filter (·.matchesReference scan.table none)).length = 1
  rowName : scan.table ∉ inventory.row.columns.map OutputColumn.name
  column : scan.column ∉ inventory.row.columns.map OutputColumn.name
  system : scan.table ∉ SuppliedAbsentCall.systemFields ∧ scan.column ∉ SuppliedAbsentCall.systemFields
  selected : Routine
  binding : inventory.definitions.filter (·.name == scan.callee) = [selected]

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match parsed : scan? q with
  | none => none
  | some s =>
    match supplied : inventory? schema with
    | none => none
    | some i =>
      if h : i.row.identity.name = s.table ∧
          (i.context.tables.filter (·.matchesReference s.table none)).length = 1 ∧
          s.table ∉ i.row.columns.map OutputColumn.name ∧ s.column ∉ i.row.columns.map OutputColumn.name ∧
          s.table ∉ SuppliedAbsentCall.systemFields ∧ s.column ∉ SuppliedAbsentCall.systemFields then
        match binding : i.definitions.filter (·.name == s.callee) with
        | [r] =>
          let all ← checkAll i i.definitions
          return ⟨i,supplied,all.down,s,parsed,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,r,binding⟩
        | _ => none
      else none

variable {schema : String} {q : Advanced.Query}

theorem Certificate.only (c : Certificate schema q) {r : Routine}
    (stored : r ∈ c.inventory.definitions) (named : r.name = c.scan.callee) :
    r = c.selected := by
  have member : r ∈ c.inventory.definitions.filter (·.name == c.scan.callee) :=
    List.mem_filter.mpr ⟨stored,by simp [named]⟩
  rw [c.binding] at member
  exact List.mem_singleton.mp member

theorem Certificate.installed (c : Certificate schema q) :
    c.selected.name = c.scan.callee ∧ Body c.inventory c.selected := by
  have member : c.selected ∈ c.inventory.definitions.filter (·.name == c.scan.callee) := by
    rw [c.binding]; simp
  obtain ⟨stored,named⟩ := List.mem_filter.mp member
  exact ⟨eq_of_beq named,c.bodies _ stored⟩

def Certificate.output (c : Certificate schema q) : OutputColumn :=
  ⟨c.scan.column,⟨.int64,true⟩,none⟩

def Certificate.fields (c : Certificate schema q) : List (String × Json) :=
  [("lateralProjection",Json.mkObj [
    ("schema",toJson "public"),("table",toJson c.scan.table),("callee",toJson c.scan.callee),
    ("helper",toJson c.inventory.context.helper.name),("field",toJson c.inventory.context.field),
    ("alias",toJson c.scan.alias),("column",toJson c.scan.column),("typeOid",toJson (20 : Nat)),
    ("wrapper",toJson (c.scan.callee != c.inventory.context.helper.name)),("lateral",toJson c.scan.lateral)])]

structure Plan (schema : String) (opts : List ExplainOption) (q : Advanced.Query) where
  options : ExplainContract.OptionsValid opts
  noExecution : explainFlag opts .analyze = false
  child : Certificate schema q

def plan? (schema : String) (opts : List ExplainOption) (q : Advanced.Query) :
    Option (Plan schema opts q) := do
  if h : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    return ⟨h.1,h.2,← check? schema q⟩
  none

end SQLean.SuppliedLateralProjection
