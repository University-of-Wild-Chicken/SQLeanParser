import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedView
import SQLean.RoutineContract.SQLFilteredRows
import SQLean.CallContract.Json

/-! A single visible SQL helper projects a field of a named input row.
A wrapper passes its parameter to this helper, optionally with OFFSET 0.
Resolve the nominal input before checking the single RETURNS TABLE
column against the declared result of the selected helper.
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

/-- Resolve both argument declarations independently. A successfully
bound name does not imply that its function accepts this argument. -/
structure Site (schema : String) (r : Routine) where
  ctx : Context
  supplied : context? schema = some ctx
  call : SuppliedDefinitionCalls.Application
  shape : SuppliedDefinitionCalls.application? r = some call
  header : headerSupportedWith r (fun arg =>
    (CompositeArguments.resolveRow? false ctx.tables arg).isSome) = true
  row : CompositeArguments.Row
  actual : CompositeArguments.resolveRow? false ctx.tables call.arg = some row
  expected : CompositeArguments.Row
  resolved : CompositeArguments.resolveRow? false ctx.tables ctx.argument = some expected
  lookup : Binding ctx r call row
  output : OutputColumn
  result : outputColumns? r = some [output]

structure Certificate (schema : String) (r : Routine) extends Site schema r where
  formal : CompositeArguments.resolveRow? false ctx.tables ctx.argument = some row
  exactResult : ctx.projection.projected.target = output.type.base
  exactField : (projectedType ctx.projection.projected.type).base = output.type.base
  integer : (output.type.base = .smallInt ∨ output.type.base = .int32 ∨ output.type.base = .int64)

variable {schema : String} {r : Routine}

theorem Site.onlyHelper (c : Site schema r) {other : Routine}
    (member : other ∈ c.ctx.registry.definitions) :
    other = c.ctx.helper ∧ other.name = c.call.callee := by
  rw [c.ctx.single] at member
  have eq := List.mem_singleton.mp member
  exact ⟨eq, by rw [eq, c.lookup.selected]⟩

theorem Certificate.onlyHelper (c : Certificate schema r) {other : Routine}
    (member : other ∈ c.ctx.registry.definitions) :
    other = c.ctx.helper ∧ other.name = c.call.callee :=
  c.toSite.onlyHelper member

def site? (schema : String) (r : Routine) : Option (Site schema r) := do
  match supplied : context? schema, shape : SuppliedDefinitionCalls.application? r with
  | some ctx, some call =>
    if header : headerSupportedWith r (fun arg =>
        (CompositeArguments.resolveRow? false ctx.tables arg).isSome) then
      match actual : CompositeArguments.resolveRow? false ctx.tables call.arg, result : outputColumns? r with
      | some row, some [out] =>
        let bound ← binding? ctx r call row
        match resolved : CompositeArguments.resolveRow? false ctx.tables ctx.argument with
        | some expected =>
          return ⟨ctx,supplied,call,shape,header,row,actual,expected,resolved,bound.down,out,result⟩
        | none => none
      | _,_ => none
    else none
  | _,_ => none

def Site.accept? (s : Site schema r) : Option (Certificate schema r) := do
  if ok : s.expected = s.row ∧
      s.ctx.projection.projected.target = s.output.type.base ∧
      (projectedType s.ctx.projection.projected.type).base = s.output.type.base ∧
      (s.output.type.base = .smallInt ∨ s.output.type.base = .int32 ∨ s.output.type.base = .int64) then
    return ⟨s,by rw [s.resolved,ok.1],ok.2.1,ok.2.2.1,ok.2.2.2⟩
  none

def check? (schema : String) (r : Routine) : Option (Certificate schema r) := do
  (← site? schema r).accept?

def Certificate.fields (c : Certificate schema r) (typeName : ScalarType → String) : List (String × Json) :=
  [("stage",toJson "sql-body"),("compositeCall",Json.mkObj [
    ("callee",toJson c.call.callee),("schema",toJson c.ctx.helper.schema),
    ("input",toJson c.row.identity.name),("inputSchema",toJson (c.row.identity.schema.getD "public")),
    ("fields",toJson (c.row.columns.map OutputColumn.name)),("argument",toJson c.call.arg.name),
    ("field",toJson c.ctx.field),("result",toJson c.output.name),("type",toJson (typeName c.output.type.base))])]

def failureConditions := conditions ++ [
  "Distinct supplied row names denote unrelated public tables, without inheritance or typed tables. No domain or user cast changes argument or assignment coercion."]

/-- A candidate must have the name and the nominal identity of the actual
parameter. Column names and types alone cannot establish this identity. -/
def Site.Applicable (s : Site schema r) (f : Routine) : Prop :=
  f ∈ s.ctx.registry.definitions ∧ f.name = s.call.callee ∧
  ∃ (arg : RoutineArgument) (row : CompositeArguments.Row), f.arguments = [arg] ∧
    CompositeArguments.resolveRow? false s.ctx.tables arg = some row ∧ row.identity = s.row.identity

theorem Site.noApplicable (s : Site schema r) (different : s.row.identity.name ≠ s.expected.identity.name) :
    ¬ ∃ f, s.Applicable f := by
  rintro ⟨f,member,_,arg,row,args,resolved,identity⟩
  rw [(s.onlyHelper member).1,s.ctx.unary] at args
  have argEq : s.ctx.argument = arg := (List.cons.inj args).1
  rw [← argEq,s.resolved] at resolved
  rw [← Option.some.inj resolved] at identity
  exact different (congrArg RelationIdentity.name identity.symm)

theorem Site.applicable (s : Site schema r) (same : s.expected = s.row) :
    s.Applicable s.ctx.helper := by
  refine ⟨?_,s.lookup.selected.symm,s.ctx.argument,s.expected,s.ctx.unary,s.resolved,?_⟩
  · rw [s.ctx.single]
    exact List.mem_singleton.mpr rfl
  · rw [same]

/-- The wrapper sees the result type declared by the helper, even when
the latter obtained that type by coercing a field of another type. -/
def Site.last (s : Site schema r) (t : ScalarType) : Option (List OutputColumn) :=
  some [⟨s.call.callee,⟨t,true⟩,t.defaultCollation⟩]

def Site.Successful (s : Site schema r) : Prop :=
  ∃ f t, s.Applicable f ∧ CompositeArguments.result? f.result = some t ∧
    bodyOutputFits r (s.last t) = true

theorem Site.noResult (s : Site schema r)
    (bad : bodyOutputFits r (s.last s.ctx.projection.projected.target) = false) :
    ¬ s.Successful := by
  rintro ⟨f,t,matched,declared,ok⟩
  have stored : CompositeArguments.result? s.ctx.helper.result =
      some s.ctx.projection.projected.target := s.ctx.projection.projected.declared
  rw [(s.onlyHelper matched.1).1,stored] at declared
  rw [← Option.some.inj declared,bad] at ok
  contradiction

/-- A failed result check can only be reported after selecting a matching
input. Both branches rule out every successful helper application. -/
inductive Refutation (s : Site schema r) where
  | input (different : s.row.identity.name ≠ s.expected.identity.name)
      (missing : ¬ ∃ f, s.Applicable f)
  | assignment (matched : s.Applicable s.ctx.helper)
      (incompatible : fieldAssignment? s.ctx.projection.projected.target s.output.type.base = some false)
      (bad : bodyOutputFits r (s.last s.ctx.projection.projected.target) = false)
      (impossible : ¬ s.Successful)

variable {s : Site schema r}

theorem Refutation.impossible (failure : Refutation s) : ¬ s.Successful := by
  cases failure with
  | input _ missing =>
    rintro ⟨f,_,matched,_⟩
    exact missing ⟨f,matched⟩
  | assignment _ _ _ impossible => exact impossible

private def integral : ScalarType → Bool
  | .smallInt | .int32 | .int64 => true
  | _ => false

def Site.refute? (site : Site schema r) : Option (Refutation site) := do
  let target := site.ctx.projection.projected.target
  guard (integral (projectedType site.ctx.projection.projected.type).base &&
    (integral target || target == .text) &&
    (integral site.output.type.base || site.output.type.base == .bool))
  if different : site.row.identity.name ≠ site.expected.identity.name then
    return .input different (site.noApplicable different)
  if h : site.expected = site.row ∧
      fieldAssignment? target site.output.type.base = some false ∧
      bodyOutputFits r (site.last target) = false then
    return .assignment (site.applicable h.1) h.2.1 h.2.2 (site.noResult h.2.2)
  none

def Refutation.issue : Refutation s → SelectContract.Diagnostic
  | .input .. => ⟨"postgresql.42883","The only visible helper takes a different named row type"⟩
  | .assignment .. => ⟨"postgresql.42P13","The helper result cannot be assigned to the declared wrapper result"⟩

def Refutation.fields (failure : Refutation s) (typeName : ScalarType → String) : List (String × Json) :=
  let reason := match failure with
    | .input .. => "nominal-row-mismatch"
    | .assignment .. => "wrapper-result-assignment"
  [("stage",toJson "sql-body"),("refutation",toJson reason),("wrapperFailure",Json.mkObj [
    ("callee",toJson s.call.callee),("schema",toJson s.ctx.helper.schema),
    ("input",toJson s.row.identity.name),("inputSchema",toJson (s.row.identity.schema.getD "public")),
    ("expectedInput",toJson s.expected.identity.name),
    ("expectedInputSchema",toJson (s.expected.identity.schema.getD "public")),
    ("field",toJson s.ctx.field),("helperType",toJson (typeName s.ctx.projection.projected.target)),
    ("result",toJson s.output.name),("declaredType",toJson (typeName s.output.type.base))])]

end SQLean.SuppliedRowWrapper
