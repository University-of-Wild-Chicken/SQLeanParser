import SQLean.RoutineContract.SQLRowConstructor
import SQLean.CallContract.Json
import SQLean.DDLContract.SchemaCreate
import SQLean.LanguageRoutineContract.Json
import SQLean.InitialCatalog.FunctionInventory

/-! Cross-check the named row certificate against additional public catalog
projections. An empty callable registry does not remove a table row type.
Creation and invocation remain separate judgments. -/
namespace SQLean.RoutineContract.SQLRowCatalog
open Advanced SelectContract

private def stock (s : LanguageRoutineContract.State) (t : ScalarType) (oid : Nat) : Bool :=
  InitialCatalog.FunctionInventory.scalar oid == some t &&
    s.types.any (fun b => b.oid == oid && b.schema == "pg_catalog" && b.ordinary &&
      b.composite == some false &&
      ConversionContract.typeName (storedOidType t).name == some (some b.schema,b.name))

private def input (s : LanguageRoutineContract.State) (a : RoutineArgument) : Bool := Id.run do
  let some t := routineType a.type | return false
  let .ok oid := LanguageRoutineContract.typeOid s a.type | return false
  return stock s t oid

/-- Resolve the declared type itself. The constructor plan already requires
an explicit ROW cast to name exactly that same type. A similarly shaped
relation or an array type with a different OID cannot substitute for it. -/
def storage? (s : LanguageRoutineContract.State) (r : Routine) (row : CompositeArguments.Row) :
    Option Nat := do
  guard (LanguageRoutineContract.legal s && s.closedTypes && s.checkFunctionBodies &&
    s.searchPath == ["pg_catalog","public"] && s.creationSchema == "public" &&
    s.temporarySchema.isNone && s.createSchemas.contains "public" && r.arguments.all (input s))
  let lang ← (LanguageRoutineContract.findLanguage s "sql").toOption
  guard (lang.oid == 14 && lang.validator == 2248)
  let ty ← match r.result with | .scalar ty | .setOf ty => some ty | _ => none
  let oid ← (LanguageRoutineContract.typeOid s ty).toOption
  let [rel] := s.declarationRelations.filter (fun d =>
    d.schema == "public" && d.name == row.identity.name && d.rowType == oid) | none
  guard (row.identity.schema.all (· == "public") && rel.columns.length == row.columns.length &&
    (rel.columns.zip row.columns).all (fun (attr,out) =>
      attr.1 == out.name && stock s out.type.base attr.2))
  return oid

private def context? (schema : String) (catalog : Catalog) (r : Routine) (row : CompositeArguments.Row) :
    Option Unit := do
  let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard ((obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => ["tables","routineRegistry","tableNamespace","languageRoutineState"].contains k ||
      (k == "rawModeVariables" && v == Lean.Json.arr #[])))
  guard (r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    catalog.all (fun t => t.schema.all (· == "public") && t.exposeUnqualified) &&
    decide (catalog.map CatalogTable.name).Nodup)
  if let some reg ← (CallContract.decodeRegistry schema).toOption then
    guard (reg.searchPath == ["public"] && reg.definitions.isEmpty)
  if let some ns ← (DDLContract.SchemaCreate.decode schema).toOption then
    guard (TableNamespace.wellFormed ns && ns.creationSchema == "public" &&
      (ns.searchPath == ["public"] || ns.searchPath == ["pg_catalog","public"]) &&
      catalog.all (fun t => TableNamespace.visible ns "public" t.name &&
        ns.searchPath.find? (fun n => ns.types.contains (n,t.name)) == some "public"))
  if let some s ← (LanguageRoutineContract.decode schema).toOption then
    guard (!s.registerSql && !s.existing.any (fun p => p.schema == "public" && p.name == r.name))
    let _ ← storage? s r row
  return ()

structure Certificate (schema : String) (catalog : Catalog) (r : Routine) where
  body : SQLRowConstructor.Certificate catalog r
  compatible : (SQLRowConstructor.compact schema || (context? schema catalog r body.row).isSome) = true

def check? (schema : String) (catalog : Catalog) (r : Routine) : Option (Certificate schema catalog r) := do
  let body ← SQLRowConstructor.check? catalog r
  if ok : SQLRowConstructor.compact schema || (context? schema catalog r body.row).isSome then
    return ⟨body,ok⟩
  none

end SQLean.RoutineContract.SQLRowCatalog
