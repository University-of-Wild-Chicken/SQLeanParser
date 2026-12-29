import SQLean.PLpgSQL.NominalInvocation

/-! Registration of a PL/pgSQL function in a supplied one-domain installation.
The argument vector checks the coherence of this compact snapshot. It is
never passed to registerPL, and a failing invocation can still compile. -/
namespace SQLean.PLpgSQL.DomainRegistration
open Advanced InitialCatalog LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

def conditions : List String := [
  "PostgreSQL 16.15 UTF8 bootstrap catalog and superuser, stock PL/pgSQL validator, check_function_bodies on and effective search path pg_catalog, public.",
  "The only added objects are the supplied public domain with the exact indicated base and checks, its automatic array and their dependencies. No shadowing, prior overload, extra hook or event trigger.",
  "The domain already exists. Registration uses symbolic domain and array identities. It establishes neither CREATE DOMAIN nor the outcome of any invocation."]

private def baseName? : Nat → Option Name
  | 21 => some "int2"
  | 23 => some "int4"
  | 25 => some "text"
  | _ => none

/-- Restrict the type projection to one complete domain and its companion.
No unrepresented domain layers, defaults or other constraints are assumed. -/
private def descriptor? (schema : String) (call : NominalInvocation.Result) : Option Json := do
  let doc ← (Json.parse schema).toOption
  let binding ← (doc.getObjVal? "plpgsqlLocalBinding").toOption
  let checks ← (binding.getObjVal? "checks").toOption
  guard (checks == .arr #[] || (call.base == 23 && checks == toJson ["VALUE > 0"]))
  guard (binding == Json.mkObj [("schema","public"),("layers",toJson [call.target]),
    ("baseOid",toJson call.base),("typmod",toJson (-1 : Int)),("notNull",toJson false),
    ("checks",checks),("default",.null)])
  return binding

structure Certificate (schema source : String) (r : Routine) where
  call : NominalInvocation.Result
  coherent : NominalInvocation.check? source r schema "routine_signature" = some call
  binding : Json
  complete : descriptor? schema call = some binding
  stock : SignatureObligation.Rejected source r
  header : InputBinding.Header stock
  same : header.plan.target = call.target
  fresh : SignatureRegistration.installationNames r call.target = true
  installed : SignatureRegistration.Certificate stock call.target false (header.plan.apply 17000)
  baseName : Name
  base : baseName? call.base = some baseName
  resolved : typeOid installed.state ⟨.named (some "pg_catalog") baseName,[]⟩ = .ok call.base

variable {schema source : String} {r : Routine}

/-- In this installation the formerly unavailable signature is filled by
the same domain used for entry. The validator checks the exact AS literal
independently of either a value or an error at invocation. -/
theorem Certificate.separation (c : Certificate schema source r) :
    ¬ Nonempty (RegisteredPL source r (some c.stock.initial)) ∧
    signature c.installed.state c.stock.decl = .ok (c.header.plan.apply 17000) ∧
    Nonempty (StoredPLDefinition source r c.stock.decl (some c.installed.state)
      c.installed.registration.registration.certificate.row.source) :=
  ⟨c.installed.noStockRegistration,c.installed.signature,c.installed.compiled⟩

def certify? (schema : String) (outer : Advanced.parse source = .ok (.routine r)) :
    Option (Certificate schema source r) := do
  let ⟨call,coherent⟩ ← (NominalInvocation.check? source r schema "routine_signature").attach
  let ⟨binding,complete⟩ ← (descriptor? schema call).attach
  let stock ← SignatureObligation.refusal? source r
  let header ← InputBinding.header? stock
  if same : header.plan.target = call.target then
    if fresh : SignatureRegistration.installationNames r call.target = true then
      let installed ← SignatureRegistration.certify? outer stock call.target false (header.plan.apply 17000)
      let ⟨baseName,base⟩ ← (baseName? call.base).attach
      match resolved : typeOid installed.state ⟨.named (some "pg_catalog") baseName,[]⟩ with
      | .ok oid =>
        if eq : oid = call.base then
          return ⟨call,coherent,binding,complete,stock,header,same,fresh,installed,baseName,base,eq ▸ resolved⟩
        else none
      | _ => none
    else none
  else none

structure Report where
  row : ProcRow
  domain : Json
  target : Name

/-- Keep stock type OIDs and represent the symbolic domain by its
qualified name, never as an assertion about a live server's OID. -/
def Report.json (c : Report) : Json :=
  let ref (oid : Nat) := if oid == 17000 then toJson ("public." ++ c.target) else toJson oid
  Json.mkObj [("schema",toJson c.row.schema),("name",toJson c.row.name),("language","plpgsql"),
    ("compiled",toJson true),("domain",c.domain),("arrayName",toJson ("_" ++ c.target)),
    ("arguments",toJson (c.row.args.map ref)),("result",ref c.row.result),
    ("returnsSet",toJson c.row.setResult),("strict",toJson c.row.strict),
    ("volatility",toJson c.row.volatility),("stockSqlstate","42704")]

def check? (schema source : String) (r : Routine) : Option Report := do
  match outer : Advanced.parse source with
  | .ok (.routine parsed) =>
    guard (parsed == r)
    let c ← certify? schema outer
    return ⟨c.installed.registration.registration.certificate.row,c.binding,c.call.target⟩
  | _ => none

end SQLean.PLpgSQL.DomainRegistration
