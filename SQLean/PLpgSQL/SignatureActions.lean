import SQLean.PLpgSQL.CreationActions

/-! Recheck a failed PL/pgSQL registration after binding the destination
and nominal declarations. Both checks use the same source and validator.
A successful CREATE says nothing about the first invocation. -/
namespace SQLean.PLpgSQL.SignatureActions
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

/-- Only declaration types can introduce catalog entries. A name found
in a delayed SQL expression cannot establish that a type exists. -/
private def localTypes : PLDeclaration → List DataType
  | .scalar d => [d.type]
  | .specified _ t .. => [t.lookupType]
  | .cursor _ _ _ formals | .cursorStatement _ _ _ formals => formals.map Prod.snd
  | _ => []

private def resultTypes : RoutineResult → List DataType
  | .scalar t | .setOf t => [t]
  | .table fields => fields.map Prod.snd
  | _ => []

private def nominal? (t : DataType) : Option Name := do
  let .named ns n := t.name.scalarBase | none
  guard (ns.all (· == "public") && ConversionContract.nameOk n &&
    !InitialCatalog.catalogNames.contains n && !n.startsWith "_")
  return n

/-- These hints choose a completion only. The compiler still checks
every destination in the resulting scope, including field lvalues. -/
private def fieldWrites : PLProgram → List Name
  | .branch _ yes no next | .branchQuery _ yes no next =>
      fieldWrites yes ++ fieldWrites no ++ fieldWrites next
  | .assignField _ f _ next => f :: fieldWrites next
  | .raiseMessage _ _ _ next | .assign _ _ next | .returnValue _ next =>
      fieldWrites next
  | _ => []

private def arrayWrite : PLProgram → Bool
  | .assignSubscript .. | .assign _ (.array _) _ => true
  | .assign _ _ next | .raiseMessage _ _ _ next => arrayWrite next
  | _ => false

structure Layout where
  target : Name
  names : List Name
  fields : List Name
  arrayDomain : Bool
  deriving DecidableEq

def layout? (d : RoutineDeclaration) (r : Routine) : Option Layout := do
  let .plpgsql block := r.body | none
  let target := d.schema.getD "public"
  guard (target == "public" || (InitialCatalog.unknownSchema target && !target.startsWith "pg_"))
  let (ds,body) := peel block
  let types := (d.arguments.map (·.type)) ++ resultTypes d.result ++ ds.flatMap localTypes
  -- A %TYPE reference must first resolve the anchored relation. Never
  -- reinterpret its placeholder type as a freestanding nominal type.
  let names := if d.typeColumns.isEmpty then (types.filterMap nominal?).eraseDups else []
  let fields := if names.isEmpty then [] else (fieldWrites body).eraseDups
  guard (fields.length ≤ 1600 && fields.all ConversionContract.nameOk &&
    names.all (fun n => n.utf8ByteSize < 63))
  return ⟨target,names,fields,arrayWrite body⟩

def Layout.searchPath (_l : Layout) := ["pg_catalog","public"]

/-- The actual OIDs of the application types are local to each server.
The projection uses consecutive private identities in base/array pairs. -/
def Layout.entries (l : Layout) : List TypeBinding :=
  l.names.zipIdx.flatMap fun (n,i) =>
    let id := 16384 + 2*i
    [⟨id,"public",n,true,true,some (id+1),some (!l.fields.isEmpty)⟩,
     ⟨id+1,"public","_" ++ n,true,true,none,some false⟩]

def Layout.model (l : Layout) (stock : State) : State :=
  {stock with
    schemas := (stock.schemas ++ [l.target]).eraseDups
    createSchemas := [l.target]
    searchPath := l.searchPath
    types := stock.types ++ l.entries}

/-- Every name in the projection must have both a visible ordinary
type and the matching array entry. Check lookup through pg_type. -/
structure Resolved (s : State) (l : Layout) : Type where
  legalState : legal s = true
  enabled : s.checkFunctionBodies = true
  ordinary : s.superuser = false
  grant : l.target ∈ s.createSchemas
  lookedUp : ∀ item ∈ l.names.zipIdx,
    typeOid s ⟨.named none item.1,[]⟩ = .ok (16384 + 2*item.2) ∧
    typeOid s ⟨.array (.named none item.1),[]⟩ = .ok (16384 + 2*item.2 + 1)

private def resolve? (s : State) (l : Layout) : Option (Resolved s l) := do
  if wf : legal s = true then
    if enabled : s.checkFunctionBodies = true then
      if ordinary : s.superuser = false then
        if grant : l.target ∈ s.createSchemas then
          if checked : l.names.zipIdx.all (fun (n,i) =>
            (typeOid s ⟨.named none n,[]⟩).toOption == some (16384 + 2*i) &&
            (typeOid s ⟨.array (.named none n),[]⟩).toOption == some (16384 + 2*i + 1)) then
            have eq : ∀ x : Except LanguageRoutineContract.Error Nat, ∀ n,
                x.toOption = some n → x = .ok n := by
              intro x n
              cases x <;> simp [Except.toOption]
            return ⟨wf,enabled,ordinary,grant,by
              intro item mem
              have both := List.all_eq_true.mp checked item mem
              simp only [Bool.and_eq_true,beq_iff_eq] at both
              exact ⟨eq _ _ both.1,eq _ _ both.2⟩⟩
          else none
        else none
      else none
    else none
  else none

structure Input (env source : String) (r : Routine) where
  compact : CreationActions.compact env = true
  stock : FreshRegistration.Input CreationActions.witness source r
  baseline : FreshRegistration.Refused stock
  layout : Layout
  chosen : layout? stock.header r = some layout
  resolved : Resolved (layout.model stock.state) layout

def Input.state (i : Input env source r) := i.layout.model i.stock.state

def Input.run (i : Input env source r) :=
  registerPL source r (some i.state) [] 1024 i.stock.parsed

structure Installation (i : Input env source r) where
  cert : RegisteredPL source r (some i.state)
  registered : i.run = .ok cert

theorem Installation.compiled {i : Input env source r} (ok : Installation i) :
    Nonempty (StoredPLDefinition source r i.stock.header (some i.state)
      ok.cert.registration.certificate.row.source) := by
  rw [Option.some.inj (i.stock.extracted.symm.trans ok.cert.header)]
  apply ok.cert.compiled
  rw [← Option.some.inj ok.cert.registration.supplied]
  exact i.resolved.enabled

/-- Successful registration is tied to the same destination, argument
types, result and set flag as the catalog projection. -/
theorem Installation.signature {i : Input env source r} (ok : Installation i) :
    let row := ok.cert.registration.certificate.row
    row.schema = i.layout.target ∧
    LanguageRoutineContract.signature i.state i.stock.header = .ok (row.args,row.result,row.setResult) := by
  have auth := ok.cert.registration.certificate.create
  have same := Option.some.inj ok.cert.registration.supplied
  have rights := congrArg State.createSchemas same
  rw [← rights] at auth
  have target : ok.cert.registration.certificate.row.schema = i.layout.target :=
    List.mem_singleton.mp auth
  refine ⟨target,?_⟩
  have header := Option.some.inj (i.stock.extracted.symm.trans ok.cert.header)
  have eq := congrArg (fun state => LanguageRoutineContract.signature state i.stock.header) same
  have next := congrArg (LanguageRoutineContract.signature ok.cert.registration.before) header
  exact (eq.trans next).trans ok.cert.registration.certificate.types

theorem Installation.changed {i : Input env source r} (ok : Installation i) :
    i.state ≠ i.stock.state := by
  intro same
  have success := congrArg (fun state =>
    (registerPL source r (some state) [] 1024 i.stock.parsed).toOption.isSome) same
  change i.run.toOption.isSome = i.stock.run.toOption.isSome at success
  rw [ok.registered,i.baseline.checked] at success
  contradiction

structure Refusal (i : Input env source r) where
  diagnostic : SelectContract.Diagnostic
  rejected : i.run = .error (.invalid diagnostic)

theorem Refusal.excludes {i : Input env source r} (bad : Refusal i) : ¬ Nonempty (Installation i) := by
  rintro ⟨ok⟩
  have h := ok.registered
  rw [bad.rejected] at h
  contradiction

inductive Verdict (i : Input env source r) where
  | accept (ok : Installation i)
  | reject (bad : Refusal i)

structure Decision (env source : String) (r : Routine) where
  input : Input env source r
  verdict : Verdict input

def check? (env source : String) (r : Routine) : Option ((a : Routine) × Decision env source a) := do
  if compact : CreationActions.compact env then
    let some ⟨a,stock,.reject prior⟩ := FreshRegistration.check? CreationActions.witness source r | none
    match chosen : layout? stock.header a with
    | none => none
    | some layout =>
      let resolved ← resolve? (layout.model stock.state) layout
      let i : Input env source a := ⟨compact,stock,prior,layout,chosen,resolved⟩
      match result : i.run with
      | .ok cert => return ⟨a,i,.accept ⟨cert,result⟩⟩
      | .error (.invalid diagnostic) =>
        guard (diagnostic.code.startsWith "postgresql.")
        return ⟨a,i,.reject ⟨diagnostic,result⟩⟩
      | _ => none
  else none

def Decision.issue (d : Decision env source r) : Option SelectContract.Diagnostic :=
  match d.verdict with
  | .accept _ => none
  | .reject bad => some bad.diagnostic

def conditions := [
  "Supply the displayed application schema and type descriptors, default type grants, ordinary role, trusted PL/pgSQL and stock PostgreSQL 16.15 settings and validator. The public path has implicit pg_catalog.",
  "The actor can create in the target schema. The signature is fresh, including for OR REPLACE. No application tables, competing overloads, event hooks or concurrent changes intervene.",
  "Enable check_function_bodies. This judgment checks registration only. The independent body report covers invocation under its own assumptions."]

private def typeJson (s : State) (oid : Nat) : Json :=
  match s.types.find? (·.oid == oid) with
  | some t => if t.schema == "public" then Json.mkObj [("schema",t.schema),("name",t.name)] else toJson oid
  | none => .null

private def Layout.json (l : Layout) : Json :=
  let desc := if l.fields.isEmpty then Json.mkObj [("kind","domain"),
    ("baseOid",toJson (if l.arrayDomain then 1007 else 23)),("constraints",Json.arr #[])]
    else Json.mkObj [("kind","composite"),("fields",toJson (l.fields.map fun n =>
      Json.mkObj [("name",toJson n),("oid",toJson 23)]))]
  toJson (l.names.map fun n => Json.mkObj [("schema","public"),("name",toJson n),("layout",desc)])

def Decision.report (d : Decision env source r) : Json :=
  let i := d.input
  let registration := match d.verdict with
    | .accept ok =>
      let row := ok.cert.registration.certificate.row
      Json.mkObj [("schema",row.schema),("name",row.name),("kind",row.kind),
        ("args",toJson (row.args.map (typeJson i.state))),("result",typeJson i.state row.result),
        ("set",toJson row.setResult)]
    | .reject _ => .null
  Json.mkObj [("kind","plpgsql-signature-validator"),("schema",i.layout.target),
    ("routine",i.stock.header.name),("searchPath",toJson i.layout.searchPath),
    ("replaceRequested",toJson i.stock.header.replace),("owner","current-user"),
    ("checkFunctionBodies",toJson true),("types",i.layout.json),("registration",registration),
    ("stockDiagnostic",i.baseline.diagnostic.code)]

end SQLean.PLpgSQL.SignatureActions
