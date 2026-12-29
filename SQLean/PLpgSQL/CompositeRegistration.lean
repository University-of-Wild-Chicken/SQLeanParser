import SQLean.LanguageRoutineContract.Json
import SQLean.PLpgSQL.CompositeArgument
import SQLean.SchemaJson

/-! Register a PL/pgSQL row consumer in the same table or standalone
composite installation used for its invocation. Resolve each physical
attribute independently, including unused fields, before compiling the
original declaration. The caller may succeed or fail at first use. -/
namespace SQLean.PLpgSQL.CompositeRegistration
open Advanced InitialCatalog LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 UTF8 in postgres as sqlean_test with the stock PL/pgSQL validator, check_function_bodies on and effective search path pg_catalog, public.",
  "One public table or standalone composite already exists with its automatic array, all live fields in physical order, default collations and no modifiers. Their type OIDs 17000 and 17001 are symbolic.",
  "No prior function, other user objects, hooks, temporary objects or concurrent catalog changes. CREATE OR REPLACE installs a new definition. Registration does not execute the caller or guarantee arithmetic success."]

structure Descriptor where
  table : CatalogTable
  relation : Bool
  attributes : CompositeReturn.Attributes

/-- Both catalog forms describe exactly one public row. Reject unmodeled
metadata, aliases, system columns, modifiers and shadowing names. -/
private def decode? (s : State) (doc : Json) : Option Descriptor := do
  let obj ← doc.getObj?.toOption
  guard ((obj.get? "routineInvocationNulls").isSome)
  let (relation,row) ← match obj.get? "tables", obj.get? "plpgsqlCompositeTypes" with
    | some (.arr #[t]),none => some (true,t)
    | some (.arr #[]),some (.arr #[t]) => some (false,t)
    | _,_ => none
  let fields ← row.getObj?.toOption
  guard (fields.toList.all fun (k,_) => ["schema","name","exposeUnqualified","columns"].contains k)
  let cols ← (fields.get? "columns").bind (·.getArr?.toOption)
  guard (!cols.isEmpty && cols.size ≤ 1600)
  for col in cols do
    let info ← col.getObj?.toOption
    guard (info.toList.all fun (k,_) => k == "name" || k == "type")
    let spelling ← (info.get? "type").bind (·.getStr?.toOption)
    guard (["smallint","integer","bigint","boolean","text"].contains spelling)
  let [table] ← (parseCatalogJson (Json.mkObj [("tables",Json.arr #[row])]).compress).toOption | none
  guard (table.schema == some "public" && table.exposeUnqualified && (table.columns.map (·.name)).Nodup)
  let attrs ← table.columns.mapM fun col => do
    guard (RuntimeSQL.simpleIdentifier col.name && ScanTransfer.ordinary table.name col.name &&
      col.type.modifiers.isEmpty)
    let oid ← (typeOid s col.type).toOption
    guard ([16,20,21,23,25].contains oid)
    return (col.name,oid)
  return ⟨table,relation,attrs⟩

variable {schema source : String} {r : Routine}

structure Certificate (schema source : String) (r : Routine) where
  outer : Advanced.parse source = .ok (.routine r)
  stock : SignatureObligation.Rejected source r
  header : InputBinding.Header stock
  doc : Json
  parsed : Json.parse schema = .ok doc
  descriptor : Descriptor
  decoded : decode? stock.initial doc = some descriptor
  supplied : descriptor.table.name = header.plan.target
  ordinary : SignatureRegistration.installationNames r descriptor.table.name = true
  projection : CompositeTransfer.Projection r
  matched : projection.plan.target = header.plan.target
  call : CompositeTransfer.Call [descriptor.table] projection doc
  state : State
  projected : state = CompositeReturn.project stock.initial header.plan.target descriptor.attributes
  filled : InputBinding.Filled header state
  identity : filled.oid = 17000
  companion : typeOid state ⟨.array (.named none header.plan.target),[]⟩ = .ok 17001
  enabled : state.checkFunctionBodies = true
  registered : RegisteredPL source r (some state)
  accepted : registerPL source r (some state) [] 1024 outer = .ok registered
  destination : registered.registration.certificate.row.schema = "public"
  language : registered.registration.certificate.lang.name = "plpgsql"
  nonStrict : registered.registration.certificate.row.strict = false
  shape : SignatureRegistration.rowShape registered.registration.certificate.row =
    CompositeArgument.shape projection.plan

theorem Certificate.aligned (c : Certificate schema source r) :
    c.header.plan.apply 17000 = CompositeArgument.shape c.projection.plan := by
  have linked := c.filled.linked
  rw [c.identity,Option.some.inj c.registered.registration.supplied,
    Option.some.inj (c.stock.read.symm.trans c.registered.header),
    c.registered.registration.certificate.types] at linked
  exact (Except.ok.inj linked).symm.trans c.shape

theorem Certificate.compiled (c : Certificate schema source r) :
    Nonempty (StoredPLDefinition source r c.stock.decl (some c.state)
      c.registered.registration.certificate.row.source) := by
  rw [Option.some.inj (c.stock.read.symm.trans c.registered.header)]
  apply c.registered.compiled
  rw [← Option.some.inj c.registered.registration.supplied]
  exact c.enabled

theorem Certificate.callUnique (c : Certificate schema source r)
    (other : CompositeTransfer.Call [c.descriptor.table] c.projection c.doc) :
    c.call.outcome = other.outcome := c.call.unique other

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def certify? (schema : String) (outer : Advanced.parse source = .ok (.routine r)) :
    Option (Certificate schema source r) := do
  let p ← CompositeTransfer.project? r
  let stock ← SignatureObligation.refusal? source r
  let header ← InputBinding.header? stock
  let ⟨matched⟩ ← requireProof (p.plan.target = header.plan.target)
  match parsed : Json.parse schema with
  | .error _ => none
  | .ok doc =>
    let ⟨desc,decoded⟩ ← (decode? stock.initial doc).attach
    let ⟨supplied⟩ ← requireProof (desc.table.name = header.plan.target)
    let ⟨ordinary⟩ ← requireProof (SignatureRegistration.installationNames r desc.table.name = true)
    let call ← CompositeTransfer.bind? [desc.table] r p doc
    let s := CompositeReturn.project stock.initial header.plan.target desc.attributes
    let filled ← InputBinding.fill? header s
    let ⟨identity⟩ ← requireProof (filled.oid = 17000)
    let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
    match companion : typeOid s ⟨.array (.named none header.plan.target),[]⟩ with
    | .ok 17001 =>
      match accepted : registerPL source r (some s) [] 1024 outer with
      | .ok reg =>
        let row := reg.registration.certificate.row
        let ⟨dest⟩ ← requireProof (row.schema = "public")
        let ⟨lang⟩ ← requireProof (reg.registration.certificate.lang.name = "plpgsql")
        let ⟨nonStrict⟩ ← requireProof (row.strict = false)
        let ⟨shape⟩ ← requireProof (SignatureRegistration.rowShape row = CompositeArgument.shape p.plan)
        return ⟨outer,stock,header,doc,parsed,desc,decoded,supplied,ordinary,p,matched,call,s,rfl,
          filled,identity,companion,enabled,reg,accepted,dest,lang,nonStrict,shape⟩
      | _ => none
    | _ => none

structure Report where
  json : Json

/-- prosrc differs between the two spellings. Keep the literal in the
compiler certificate and report the common catalog attributes here. -/
def Certificate.report (c : Certificate schema source r) : Report :=
  let d := c.descriptor
  let attrs := d.attributes.map fun (name,oid) => Json.mkObj [("name",toJson name),("typeOid",toJson oid)]
  let desc := Json.mkObj [("schema","public"),("name",toJson d.table.name),
    ("kind",toJson (if d.relation then "table" else "composite")),
    ("typeOid",toJson (17000 : Nat)),("arrayOid",toJson (17001 : Nat)),("attributes",toJson attrs)]
  let fn := c.registered.registration.certificate.row.reportJson
  let fields := match fn with | .obj obj => Json.obj (obj.erase "source") | _ => fn
  ⟨Json.mkObj [("descriptor",desc),("function",fields),("stockSqlstate","42704"),
    ("operation",toJson c.projection.plan.label),("replaceRequested",toJson r.replace),
    ("validator",toJson c.registered.registration.certificate.lang.validator),("compiled",toJson true)]⟩

def check? (schema source : String) (r : Routine) : Option Report := do
  let doc ← (Json.parse schema).toOption
  guard ((doc.getObjVal? "routineInvocationNulls").isOk && (doc.getObjVal? "routineInvocationArguments").isOk)
  match outer : Advanced.parse source with
  | .ok (.routine parsed) =>
    guard (parsed == r)
    return (← certify? schema outer).report
  | _ => none

end SQLean.PLpgSQL.CompositeRegistration
