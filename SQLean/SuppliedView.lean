import SQLean.AggregateContract.Checker
import SQLean.AdvancedParser
import SQLean.PostgresGrammar
import SQLean.PostgresGrammar.ReductionErrors
import SQLean.InitialCatalog.Relations
import SQLean.SuppliedAbsentCall
import SQLean.SystemAttributeContract.Spec
import SQLean.ViewDefinitionContract.Checker

/-! Shared creation premises for a fresh ordinary public view over a
supplied table catalog. The statement and the raw grammar proof always
refer to the same input. -/
namespace SQLean.SuppliedView
open Advanced

private def ordinary (tables : Catalog) : Bool :=
  SystemAttributeContract.ordinary tables && tables.all fun t =>
    t.schema.getD "public" == "public" && !InitialCatalog.relationNames.contains t.name &&
    !InitialCatalog.catalogNames.contains t.name && t.columns.all (·.type.modifiers.isEmpty)

private def targetFree (tables : Catalog) (target : ViewContract.ViewName) : Bool :=
  target.schema == "public" && !InitialCatalog.relationNames.contains target.name &&
    !InitialCatalog.catalogNames.contains target.name && TableNamespace.idOK ("_" ++ target.name) &&
    tables.all (fun t => t.name != "_" ++ target.name && "_" ++ t.name != target.name)

private def namespaceFor (tables : Catalog) :=
  ViewDefinitionContract.namespaceFor none tables [] {}

def Header (schema : String) (tables : Catalog) (target : ViewContract.ViewName) : Prop :=
  SuppliedAbsentCall.definitionInput schema = true ∧ ordinary tables = true ∧
  ViewContract.inventoryValid tables [] = true ∧
  ViewDefinitionContract.legal (namespaceFor tables) {} tables = true ∧
  ViewContract.ordinaryName target = true ∧ ViewContract.baseObject tables target = false ∧
  targetFree tables target = true

instance (schema tables target) : Decidable (Header schema tables target) := by
  unfold Header
  infer_instance

/-- A successful source-level judgment retains the stored query and
the raw grammar actions for the same text. -/
structure Checked (proofOf : ViewStatement → Type) (source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  command : ViewStatement
  parsed : Advanced.parse source = .ok (.view command)
  proof : proofOf command

def parsePostgreSQL? {proofOf : ViewStatement → Type}
    (check? : (cmd : ViewStatement) → Option (proofOf cmd)) (source : String) :
    Option (Checked proofOf source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.view cmd) => return ⟨grammar,actions,cmd,parsed,← check? cmd⟩
    | _ => none
  else none

end SQLean.SuppliedView
