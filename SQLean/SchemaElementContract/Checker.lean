import SQLean.SchemaElementContract.Spec
import SQLean.SchemaContract.Checker
import SQLean.DDLContract.SchemaCreate
import SQLean.ViewDefinitionContract.Checker
import SQLean.IndexContract.Checker
import SQLean.IndexDefinitionContract.Checker

namespace SQLean.SchemaElementContract
open Advanced SelectContract

private def need (q : Prop) [Decidable q] (err : Failure) : Except Failure (PLift q) :=
  if h : q then .ok ⟨h⟩ else .error err

private def sql (code : String) := invalid ("postgresql." ++ code) "CREATE SCHEMA element rejected"
private def gap := unsupported "schema_element.context" "This child requires further object, dependency or privilege information"

private def one (p : Profile) (s : Objects) (fuel : Nat) :
    (e : SchemaElement) → Except Failure ((out : Objects) × Step p s e out)
  | .table t => do
    let c ← DDLContract.SchemaCreate.check p s.tables [] s.ns t fuel
    return ⟨_,.table c⟩
  | .view d => do
    -- The new schema takes precedence. Missing dependencies may resolve on the outer search path.
    let ⟨visible⟩ ← need (localVisibility s = true) gap
    let c ← match ViewDefinitionContract.check p s.tables s.ns s.views {d with schema := some s.ns.creationSchema} fuel with
      | .error (.invalid _) => .error gap
      | other => other
    let ⟨fresh⟩ ← need (c.replaced = false) gap
    let ⟨fits⟩ ← need (TableNamespace.idOK ("_" ++ c.id.2) = true) gap
    let ⟨free⟩ ← need ((c.id.1,"_" ++ c.id.2) ∉ s.ns.types) gap
    return ⟨_,.view visible c fresh fits free⟩
  | .sequence c => do
    let ⟨created⟩ ← need (c.create = true) gap
    let ⟨opts⟩ ← need (c.options.all SequenceContract.regularOption = true) gap
    let ⟨unique⟩ ← need (c.options.map SequenceContract.optionKey).Nodup (sql "42601")
    let ⟨unowned⟩ ← need ((SequenceContract.ownedOption c.options).join = none) gap
    unless c.options.all SequenceContract.numberInRange do throw gap
    let ⟨bounds⟩ ← need ((SequenceContract.parameters none c.options).legal = true) (sql "22023")
    let ⟨persistence⟩ ← need (c.persistence ≠ .temporary) (sql "42P16")
    let ⟨name⟩ ← need (TableNamespace.idOK c.target.name = true) gap
    let ⟨fresh⟩ ← need ((s.ns.creationSchema,c.target.name) ∉ s.ns.relations)
      (if c.conditional then gap else sql "42P07")
    let ⟨free⟩ ← need ((s.ns.creationSchema,c.target.name) ∉ s.ns.types) gap
    return ⟨_,.sequence created persistence name fresh free opts unique unowned bounds⟩
  | .index i => do
    let ⟨ordinary⟩ ← need (i.concurrently = false) (sql "25001")
    let c ← IndexContract.check p s.tables (some (indexState s)) {i with schema := some s.ns.creationSchema} fuel
    return ⟨_,.index ordinary c⟩
  | .indexDefinition i => do
    let ⟨ordinary⟩ ← need (i.concurrently = false) (sql "25001")
    let c ← IndexDefinitionContract.check p s.tables (some (indexState s)) s.indexLayout (scopedIndex s i) fuel
    return ⟨_,.writtenIndex ordinary c⟩
  | .trigger _ | .grant _ | .extendedGrant _ => throw gap

private def many (p : Profile) (fuel : Nat) (s : Objects) :
    (es : List SchemaElement) → Except Failure ((out : Objects) × Steps p s es out)
  | [] => return ⟨s,.nil⟩
  | e :: es => do
    let ⟨mid,child⟩ ← one p s fuel e
    let ⟨out,rest⟩ ← many p fuel mid es
    return ⟨out,.cons child rest⟩

def check (p : Profile) (env : Option SchemaContract.Context) (outer : Option TableNamespace.State) (cmd : CreateSchema) (es : List SchemaElement) (fuel : Nat)
    (layout : Option IndexDefinitionContract.Layout := none) :
    Except Failure (Certificate p env outer cmd es layout) := do
  if fuel == 0 then throw exhausted
  let ⟨raw⟩ ← (show Except Failure (PLift (actionError cmd es = none)) from
    match actionError cmd es with
    | none => .ok ⟨rfl⟩
    | some code => .error (sql code))
  let ⟨nonempty⟩ ← need (es ≠ []) gap
  let ⟨condition⟩ ← need (cmd.ifNotExists = false) (sql "0A000")
  let header ← SchemaContract.check env cmd fuel
  let ⟨created⟩ ← need (header.created = true) gap
  let ns := SchemaContract.schemaName cmd header.requestedOwner
  let ⟨names⟩ ← need (es.all (fun e => (namespaceOf e).all (· == ns)) = true) (sql "42P15")
  let ⟨shape⟩ ← (show Except Failure (PLift (defect? es = none)) from
    match defect? es with
    | none => .ok ⟨rfl⟩
    | some issue => .error (sql issue.code))
  let ⟨out,proof⟩ ← many p fuel (initial ns outer layout) (scheduled es)
  return ⟨header,raw,shape,condition,created,nonempty,names,out,proof⟩

end SQLean.SchemaElementContract
