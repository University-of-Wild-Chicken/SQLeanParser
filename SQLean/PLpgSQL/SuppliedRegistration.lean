import SQLean.PLpgSQL.SignatureActions
import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedView

/-! PL/pgSQL creation over ordinary supplied tables and a closed empty
public routine registry. The projection supplies positive type bindings.
Missing declarations and anchored types need independent catalog facts. -/
namespace SQLean.PLpgSQL.SuppliedRegistration
open Advanced LanguageRoutineContract PostgresScript.PLDefinition
open Lean (Json toJson)

private def scalar (stock : State) (t : DataType) : Bool :=
  t.modifiers.isEmpty && (typeOid stock t).toOption.any ([16,20,21,23,25,1790].contains ·)

private def declaration (stock : State) : PLDeclaration → Bool
  | .scalar d => scalar stock d.type
  | .recordVar _ => true
  | .cursor _ _ _ args | .cursorStatement _ _ _ args => args.all fun a => scalar stock a.2
  | _ => false

/-- After the outer declarations, only traverse statements that cannot
introduce another type lookup. In particular do not infer a missing local
%TYPE or %ROWTYPE from a list of tables. -/
private def simple : PLProgram → Bool
  | .done => true
  | .skip next | .returnVoid next | .returnValue _ next | .returnNext _ next
  | .returnRows _ next | .returnQuery _ _ next | .intoRows _ _ _ next
  | .selectInto _ _ _ _ next | .assign _ _ next | .perform _ next | .performRows _ next
  | .cursorAction _ _ next | .openQuery _ _ _ next | .openRows _ _ _ next
  | .openExecute _ _ _ _ next | .transfer _ _ _ next => simple next
  | .branch _ yes no next | .branchQuery _ yes no next => simple yes && simple no && simple next
  | .loopStmt _ _ body next | .forQuery _ _ _ body next | .forExplain _ _ _ _ body next
  | .forRows _ _ _ body next => simple body && simple next
  | _ => false

private def signatureOK (stock : State) (tables : Catalog) (d : RoutineDeclaration) : Bool :=
  d.schema.all (· == "public") && d.languages == ["plpgsql"] && d.sources.length == 1 &&
  d.clauses.length == 2 && d.defaults.isEmpty && d.typeColumns.isEmpty &&
  d.arguments.all (fun a => a.mode == .input && scalar stock a.type) &&
  match d.result with
  | .voidFunction => true
  | .scalar t => scalar stock t
  | .setOf t =>
    scalar stock t || match t.name with
    | .named ns n => ns.all (· == "public") && t.modifiers.isEmpty && tables.any (·.name == n)
    | _ => false
  | _ => false

/-- Use the same fresh row/array pairs as the nominal signature checker.
No application OID from this model is part of the output. -/
def layout (ts : Catalog) : SignatureActions.Layout :=
  ⟨"public",ts.map CatalogTable.name,[],false⟩

def descriptor? (stock : State) (item : CatalogTable × Nat) : Option DeclarationRelation := do
  let (t,i) := item
  let columns ← t.columns.mapM fun c => do
    let oid ← (typeOid stock c.type).toOption
    return (c.name,oid)
  return ⟨"public",t.name,16384 + 2*i,columns⟩

def project? (ts : Catalog) (header : RoutineDeclaration) (r : Routine) : Option State := do
  let .plpgsql block := r.body | none
  let stock ← InitialCatalog.creation? header
  let (decls,body) := peel block
  guard (signatureOK stock ts header && decls.all (declaration stock) && simple body)
  guard (SuppliedView.ordinary ts && ViewContract.inventoryValid ts [] && DDLContract.isolatedTables ts)
  guard (ts.all fun t => !t.name.startsWith "_" && t.name.utf8ByteSize < 63 &&
    !InitialCatalog.catalogNames.contains ("_" ++ t.name) && t.name != header.name &&
    "_" ++ t.name != header.name && t.keys.isEmpty)
  let descriptors ← ts.zipIdx.mapM (descriptor? stock)
  let entries := (layout ts).entries.map fun t => {t with composite := some t.arrayOid.isSome}
  return {stock with
    actor := "sqlean_author", superuser := false, createSchemas := ["public"]
    types := stock.types ++ entries
    visibleRelations := stock.visibleRelations.map (· ++ ts.map (fun t => ("public",t.name)))
    declarationRelations := descriptors}

structure Input (env source : String) (r : Routine) where
  snapshot : SuppliedAbsentCall.Snapshot
  decoded : SuppliedAbsentCall.decode? env = some snapshot
  inventory : SuppliedDefinitionCalls.Inventory env snapshot
  parsed : Advanced.parse source = .ok (.routine r)
  header : RoutineDeclaration
  extracted : Advanced.quotedRoutineHeader? source = some header
  state : State
  projected : project? snapshot.tables header r = some state
  resolved : SignatureActions.Resolved state (layout snapshot.tables)

def Input.run (i : Input env source r) :=
  registerPL source r (some i.state) [] 1024 i.parsed

structure Installed (i : Input env source r) where
  cert : RegisteredPL source r (some i.state)
  checked : i.run = .ok cert

theorem Installed.stored {i : Input env source r} (ok : Installed i) :
    Nonempty (StoredPLDefinition source r i.header (some i.state)
      ok.cert.registration.certificate.row.source) := by
  rw [Option.some.inj (i.extracted.symm.trans ok.cert.header)]
  apply ok.cert.compiled
  rw [← Option.some.inj ok.cert.registration.supplied]
  exact i.resolved.enabled

theorem Installed.signature {i : Input env source r} (ok : Installed i) :
    let row := ok.cert.registration.certificate.row
    row.name = i.header.name ∧
    LanguageRoutineContract.signature i.state i.header = .ok (row.args,row.result,row.setResult) := by
  have header := Option.some.inj (i.extracted.symm.trans ok.cert.header)
  have state := Option.some.inj ok.cert.registration.supplied
  have observed := congrArg (fun s => LanguageRoutineContract.signature s i.header) state
  have declaration := congrArg (LanguageRoutineContract.signature ok.cert.registration.before) header
  exact ⟨ok.cert.registration.certificate.name.trans (congrArg (·.name) header.symm),
    (observed.trans declaration).trans ok.cert.registration.certificate.types⟩

structure Refused (i : Input env source r) where
  diagnostic : SelectContract.Diagnostic
  checked : i.run = .error (.invalid diagnostic)

theorem Refused.excludes {i : Input env source r} (bad : Refused i) : ¬ Nonempty (Installed i) := by
  rintro ⟨ok⟩
  have h := ok.checked
  rw [bad.checked] at h
  contradiction

inductive Decision (i : Input env source r) where
  | accept (ok : Installed i)
  | reject (bad : Refused i)

def check? (env source : String) (r : Routine) :
    Option ((a : Routine) × (i : Input env source a) × Decision i) := do
  let .plpgsql _ := r.body | none
  match decoded : SuppliedAbsentCall.decode? env with
  | none => none
  | some s =>
    let some inv := SuppliedDefinitionCalls.inventory? env s | none
    match parsed : Advanced.parse source with
    | .ok (.routine a) =>
      guard (a == r)
      match extracted : Advanced.quotedRoutineHeader? source with
      | none => none
      | some header =>
        match projected : project? s.tables header a with
        | none => none
        | some state =>
          let resolved ← SignatureActions.resolve? state (layout s.tables)
          let i : Input env source a := ⟨s,decoded,inv.down,parsed,header,extracted,state,projected,resolved⟩
          match outcome : i.run with
          | .ok cert => return ⟨a,i,.accept ⟨cert,outcome⟩⟩
          | .error (.invalid diagnostic) =>
            guard (["postgresql.42601","postgresql.22005","postgresql.0A000"].contains diagnostic.code)
            return ⟨a,i,.reject ⟨diagnostic,outcome⟩⟩
          | _ => none
    | _ => none

def Installed.report {i : Input env source r} (ok : Installed i) : Json :=
  let row := ok.cert.registration.certificate.row
  let render := SignatureActions.typeJson i.state
  Json.mkObj [("schema",row.schema),("name",row.name),("kind",row.kind),
    ("args",toJson (row.args.map render)),("result",render row.result),("set",toJson row.setResult)]

def conditions := [
  "The supplied ordinary public tables have the listed live columns in physical order. Their row and array types are visible. The public routine registry is complete and empty.",
  "Stock PostgreSQL 16.15 pg_catalog precedes public. The ordinary creator has CREATE and USAGE in public, stock type and trusted PL/pgSQL privileges, the stock validator and check_function_bodies enabled. No temporary objects, hooks or concurrent changes intervene.",
  "This checks creation only. Delayed SQL analysis, invocation and execution require separate checks."]

end SQLean.PLpgSQL.SuppliedRegistration
