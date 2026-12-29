import SQLean.SchemaJson
import SQLean.InitialCatalog.SignatureRegistration
import SQLean.PLpgSQL.CompositeReturn
import SQLean.PLpgSQL.CompositeTransfer

/-! A public table or standalone composite can supply the missing row
identity of a PL/pgSQL declaration. Register the original source against
that installation with the validator enabled. The supplied arguments only
select the caller context. No invocation result is evidence of compilation. -/
namespace SQLean.PLpgSQL.RowRegistration
open Advanced InitialCatalog LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15 in postgres as bootstrap superuser sqlean_test. The search path is pg_catalog, public. The supplied public table or standalone composite and its automatic array are present before CREATE. Their OIDs 17000 and 17001 are symbolic.",
  "The descriptor lists all live fields in physical order, with stock scalar types, default collations and no modifiers. No other user definitions, temporary objects, hooks or concurrent changes affect lookup.",
  "The stock PL/pgSQL validator checks the original body with check_function_bodies on. Registration does not execute the body, resolve deferred SQL or guarantee a successful invocation."]

inductive Kind where
  | table | composite
  deriving BEq, Repr

structure Binding where
  kind : Kind
  target : Name
  fields : CompositeReturn.Attributes
  shape : SignatureRegistration.Shape
  deriving BEq, Repr

private def descriptor (s : State) (table : CatalogTable) : Option CompositeReturn.Attributes := do
  guard (table.schema == some "public" && table.exposeUnqualified && !table.columns.isEmpty &&
    table.columns.length ≤ 1600 && (table.columns.map (·.name)).Nodup)
  let columns ← tableRow? [table] none table.name
  guard (columns.map (·.name) == table.columns.map (·.name))
  table.columns.mapM fun c => do
    guard (RuntimeSQL.simpleIdentifier c.name && ScanTransfer.ordinary table.name c.name &&
      c.type.modifiers.isEmpty)
    let oid ← (typeOid s c.type).toOption
    guard ([20,23,1043].contains oid)
    return (c.name,oid)

/-- Read precisely one explicitly visible descriptor. The same catalog
decoder is used by the invocation checker. Unknown metadata, shadowing
declarations, and multiple sources of row identity stay outside. -/
def binding? (schema : String) (r : Routine) (s : State) : Option Binding := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all (fun (k,_) => ["tables","plpgsqlCompositeTypes","routineInvocationArguments"].contains k))
  let args ← (obj.get? "routineInvocationArguments").bind (·.getArr?.toOption)
  let (kind,row) ← match obj.get? "tables",obj.get? "plpgsqlCompositeTypes" with
    | some (.arr #[t]),none => some (Kind.table,t)
    | some (.arr #[]),some (.arr #[t]) => some (Kind.composite,t)
    | _,_ => none
  let desc ← row.getObj?.toOption
  guard (desc.toList.all fun (k,_) => ["schema","name","exposeUnqualified","columns"].contains k)
  let raw ← (desc.get? "columns").bind (·.getArr?.toOption)
  for col in raw do
    let keys ← col.getObj?.toOption
    guard (keys.toList.all fun (k,_) => k == "name" || k == "type")
    let spelling ← (keys.get? "type").bind (·.getStr?.toOption)
    guard (["integer","bigint","varchar"].contains spelling)
  let [table] ← (parseCatalogJson (Json.mkObj [("tables",Json.arr #[row])]).compress).toOption | none
  guard (SignatureRegistration.installationNames r table.name && !r.replace && r.properties.isEmpty)
  let attrs ← descriptor s table
  let named := fun (ns : Option Name) (n : Name) => ns.all (· == "public") && n == table.name
  let shape ← match r.arguments,r.result with
    | [],.setOf ⟨.named ns n,[]⟩ => do
      guard (args.isEmpty && named ns n)
      pure ([],17000,true)
    | [],.scalar ⟨.named ns n,[]⟩ => do
      guard (args.isEmpty && named ns n)
      pure ([],17000,false)
    | [a],.scalar t => do
      let .named ns n := a.type.name | none
      guard (named ns n && a.type.modifiers.isEmpty && (typeOid s t).toOption == some 23)
      let p ← CompositeTransfer.project? r
      guard (p.plan.target == table.name)
      let _ ← CompositeTransfer.inputs? [table] r p.plan doc
      pure ([17000],23,false)
    | _,_ => none
  return ⟨kind,table.name,attrs,shape⟩

variable {schema source : String} {r : Routine}

structure Certificate (schema source : String) (r : Routine) where
  outer : Advanced.parse source = .ok (.routine r)
  blocked : SignatureObligation.Rejected source r
  binding : Binding
  supplied : binding? schema r blocked.initial = some binding
  state : State
  projected : state = CompositeReturn.project blocked.initial binding.target binding.fields
  named : typeOid state ⟨.named none binding.target,[]⟩ = .ok 17000
  companion : typeOid state ⟨.array (.named none binding.target),[]⟩ = .ok 17001
  enabled : state.checkFunctionBodies = true
  registered : RegisteredPL source r (some state)
  accepted : registerPL source r (some state) [] 1024 outer = .ok registered
  destination : registered.registration.certificate.row.schema = "public"
  language : registered.registration.certificate.lang.name = "plpgsql"
  shape : SignatureRegistration.rowShape registered.registration.certificate.row = binding.shape

theorem Certificate.compiled (c : Certificate schema source r) :
    Nonempty (StoredPLDefinition source r c.blocked.decl (some c.state)
      c.registered.registration.certificate.row.source) := by
  rw [Option.some.inj (c.blocked.read.symm.trans c.registered.header)]
  apply c.registered.compiled
  rw [← Option.some.inj c.registered.registration.supplied]
  exact c.enabled

theorem Certificate.resolved (c : Certificate schema source r) :
    signature c.state c.blocked.decl = .ok c.binding.shape := by
  rw [Option.some.inj c.registered.registration.supplied,
      Option.some.inj (c.blocked.read.symm.trans c.registered.header)]
  exact c.registered.registration.certificate.types.trans (congrArg Except.ok c.shape)

theorem Certificate.stockRejected (c : Certificate schema source r)
    (validator : String → Prop) :
    ¬ Nonempty (LanguageRoutineContract.Certificate c.blocked.initial c.blocked.decl validator) :=
  c.blocked.noRegistration validator

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def certify? (schema : String) (outer : Advanced.parse source = .ok (.routine r)) :
    Option (Certificate schema source r) := do
  let blocked ← SignatureObligation.refusal? source r
  let ⟨binding,supplied⟩ ← (binding? schema r blocked.initial).attach
  let s := CompositeReturn.project blocked.initial binding.target binding.fields
  let ⟨enabled⟩ ← requireProof (s.checkFunctionBodies = true)
  match named : typeOid s ⟨.named none binding.target,[]⟩,
      companion : typeOid s ⟨.array (.named none binding.target),[]⟩ with
  | .ok 17000,.ok 17001 =>
    match accepted : registerPL source r (some s) [] 1024 outer with
    | .ok reg =>
      let ⟨dest⟩ ← requireProof (reg.registration.certificate.row.schema = "public")
      let ⟨lang⟩ ← requireProof (reg.registration.certificate.lang.name = "plpgsql")
      let ⟨shape⟩ ← requireProof (SignatureRegistration.rowShape reg.registration.certificate.row = binding.shape)
      return ⟨outer,blocked,binding,supplied,s,rfl,named,companion,enabled,reg,accepted,dest,lang,shape⟩
    | _ => none
  | _,_ => none

structure Report where
  json : Json

def Certificate.report (c : Certificate schema source r) : Report :=
  let b := c.binding
  let row := c.registered.registration.certificate.row
  let attrs := b.fields.map fun (n,oid) => Json.mkObj [("name",toJson n),("typeOid",toJson oid)]
  let descriptor := Json.mkObj [("schema",toJson "public"),("name",toJson b.target),
    ("kind",toJson (if b.kind == .table then "table" else "composite")),
    ("typeOid",toJson (17000 : Nat)),("arrayOid",toJson (17001 : Nat)),("attributes",toJson attrs)]
  let fn := Json.mkObj [("schema",toJson row.schema),("name",toJson row.name),("kind",toJson row.kind),
    ("owner",toJson row.owner),("languageOid",toJson row.language),("inputs",toJson row.args),
    ("argumentNames",toJson row.argumentNames),("result",toJson row.result),
    ("returnsSet",toJson row.setResult),("strict",toJson row.strict),("volatility",toJson row.volatility),
    ("parallel",toJson row.parallelSafety)]
  ⟨Json.mkObj [("descriptor",descriptor),("function",fn),("stockSqlstate",toJson "42704"),
    ("validator",toJson c.registered.registration.certificate.lang.validator),("compiled",toJson true)]⟩

def check? (schema source : String) (r : Routine) : Option Report := do
  match outer : Advanced.parse source with
  | .ok (.routine parsed) =>
    guard (parsed == r)
    return (← certify? schema outer).report
  | _ => none

end SQLean.PLpgSQL.RowRegistration
