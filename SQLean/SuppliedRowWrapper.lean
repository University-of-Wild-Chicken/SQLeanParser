import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedView
import SQLean.RoutineContract.SQLFilteredRows
import SQLean.CallContract.Json

/-! A single visible SQL helper projects a field of a named input row.
The wrapper passes that same row to the helper. Its sole RETURNS TABLE
column must have the exact scalar result type. The query may have OFFSET 0.
This is body analysis, with no registration or execution transition. -/
namespace SQLean.SuppliedRowWrapper
open Advanced SelectContract RoutineContract
open Lean (Json toJson)

def projectField? : Advanced.Expr → Option Name
  | .column (some "1") field none => some field
  | _ => none

def conditions := SuppliedAbsentCall.conditions ++ [
  "The single registered SQL function has the supplied definition, row identity and visible field order. The owner can use the types and function. There are no temporary objects or concurrent catalog changes.",
  "The stock SQL validator checks the body with check_function_bodies enabled. Registration, volatility promises and actual execution remain external."]

/-- Ordinary procedure lookup discards non-scalar types when constructing a
signature. Retain the registered declaration and resolve its input against
the very same catalog as the wrapper. Never interpret this registry as empty. -/
structure Context where
  tables : Catalog
  registry : CallContract.Registry
  path : registry.searchPath = ["public"]
  helper : Routine
  single : registry.definitions = [helper]
  publicName : helper.schema = some "public"
  argument : RoutineArgument
  unary : helper.arguments = [argument]
  projection : SQLFilteredRows.DirectProjection tables helper
  field : Name
  selected : projectField? projection.projected.lowered = some field
  scalar : (helper.result matches .scalar _) = true
  accepted : projection.projected.accepted = true

def context? (schema : String) : Option Context := do
  let doc ← (Json.parse schema).toOption
  let fields ← doc.getObj?.toOption
  guard (fields.size == 2 && fields.contains "tables" && fields.contains "routineRegistry")
  let raw ← (doc.getObjVal? "tables").toOption
  guard (SuppliedAbsentCall.definitionInput (Json.mkObj [("tables",raw)]).compress)
  let tables ← (Advanced.decodeCatalogJson schema).toOption
  guard (SuppliedView.ordinary tables)
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard reg.dropConditions.isNone
  if path : reg.searchPath = ["public"] then
    match single : reg.definitions with
    | [helper] =>
      match unary : helper.arguments with
      | [arg] =>
        let proof ← SQLFilteredRows.direct? tables helper
        match selected : projectField? proof.projected.lowered with
        | some field =>
          if ok : helper.schema = some "public" ∧ (helper.result matches .scalar _) = true ∧
              proof.projected.accepted = true then
            return ⟨tables,reg,path,helper,single,ok.1,arg,unary,proof,field,selected,ok.2.1,ok.2.2⟩
          none
        | none => none
      | _ => none
    | _ => none
  else none

/-- Exclude self-reference, function-style attribute selection, stock
overloads and type conversion before establishing the application. -/
structure Binding (ctx : Context) (r : Routine) (call : SuppliedDefinitionCalls.Application)
    (row : CompositeArguments.Row) : Prop where
  selected : call.callee = ctx.helper.name
  other : call.callee ≠ r.name
  ordinary : call.callee ∉ InitialCatalog.routineNames
  stockType : call.callee ∉ InitialCatalog.catalogNames
  rowType : call.callee ∉ ctx.tables.map CatalogTable.name
  field : call.callee ∉ row.columns.map OutputColumn.name
  system : call.callee ∉ SuppliedAbsentCall.systemFields

def binding? (ctx : Context) (r : Routine) (call : SuppliedDefinitionCalls.Application)
    (row : CompositeArguments.Row) : Option (PLift (Binding ctx r call row)) := do
  if h : call.callee = ctx.helper.name ∧ call.callee ≠ r.name ∧
      call.callee ∉ InitialCatalog.routineNames ∧ call.callee ∉ InitialCatalog.catalogNames ∧
      call.callee ∉ ctx.tables.map CatalogTable.name ∧
      call.callee ∉ row.columns.map OutputColumn.name ∧ call.callee ∉ SuppliedAbsentCall.systemFields then
    return ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  none

structure Certificate (schema : String) (r : Routine) where
  ctx : Context
  supplied : context? schema = some ctx
  call : SuppliedDefinitionCalls.Application
  shape : SuppliedDefinitionCalls.application? r = some call
  header : headerSupportedWith r (fun arg =>
    (CompositeArguments.resolveRow? false ctx.tables arg).isSome) = true
  row : CompositeArguments.Row
  actual : CompositeArguments.resolveRow? false ctx.tables call.arg = some row
  formal : CompositeArguments.resolveRow? false ctx.tables ctx.argument = some row
  lookup : Binding ctx r call row
  output : OutputColumn
  result : outputColumns? r = some [output]
  exactResult : ctx.projection.projected.target = output.type.base
  exactField : (projectedType ctx.projection.projected.type).base = output.type.base
  integer : (output.type.base = .smallInt ∨ output.type.base = .int32 ∨ output.type.base = .int64)

variable {schema : String} {r : Routine}

theorem Certificate.onlyHelper (c : Certificate schema r) {other : Routine}
    (member : other ∈ c.ctx.registry.definitions) :
    other = c.ctx.helper ∧ other.name = c.call.callee := by
  rw [c.ctx.single] at member
  have eq := List.mem_singleton.mp member
  exact ⟨eq, by rw [eq, c.lookup.selected]⟩

def check? (schema : String) (r : Routine) : Option (Certificate schema r) := do
  match supplied : context? schema, shape : SuppliedDefinitionCalls.application? r with
  | some ctx, some call =>
    if header : headerSupportedWith r (fun arg =>
        (CompositeArguments.resolveRow? false ctx.tables arg).isSome) then
      match actual : CompositeArguments.resolveRow? false ctx.tables call.arg, result : outputColumns? r with
      | some row, some [out] =>
        let bound ← binding? ctx r call row
        if ok : CompositeArguments.resolveRow? false ctx.tables ctx.argument = some row ∧
            ctx.projection.projected.target = out.type.base ∧
            (projectedType ctx.projection.projected.type).base = out.type.base ∧
            (out.type.base = .smallInt ∨ out.type.base = .int32 ∨ out.type.base = .int64) then
          return ⟨ctx,supplied,call,shape,header,row,actual,ok.1,bound.down,out,result,
            ok.2.1,ok.2.2.1,ok.2.2.2⟩
        none
      | _,_ => none
    else none
  | _,_ => none

def Certificate.fields (c : Certificate schema r) (typeName : ScalarType → String) : List (String × Json) :=
  [("stage",toJson "sql-body"),("compositeCall",Json.mkObj [
    ("callee",toJson c.call.callee),("schema",toJson c.ctx.helper.schema),
    ("input",toJson c.row.identity.name),("inputSchema",toJson (c.row.identity.schema.getD "public")),
    ("fields",toJson (c.row.columns.map OutputColumn.name)),("argument",toJson c.call.arg.name),
    ("field",toJson c.ctx.field),("result",toJson c.output.name),("type",toJson (typeName c.output.type.base))])]

end SQLean.SuppliedRowWrapper
