import SQLean.SuppliedTableAs
import SQLean.RoutineContract.InitialFamilyRegistration

/-! In a quoted SQL function, CREATE TABLE AS analyzes the input query
during validation. Its SELECT is not the function's result. Destination
checks and table registration belong to invocation. -/
namespace SQLean.SuppliedUtilityFunction
open Advanced SelectContract RoutineContract LanguageRoutineContract

def conditions := SuppliedTableAs.conditions ++ [
  "The fresh public function uses the stock SQL validator with check_function_bodies enabled. The role may create and invoke it. The table snapshot and search path hold when analyzing the body and at invocation.",
  "The table catalog describes effects of one invocation only. It does not install a callable routine in the supplied registry."]

/-- The CLI's own DDL catalog spells out both false column flags.
Normalize only that spelling and check that decoding is unchanged. -/
private def normalize? (schema : String) : Option String := do
  if SuppliedAbsentCall.definitionInput schema then return schema
  let doc ← (Lean.Json.parse schema).toOption
  let tables ← (doc.getObjVal? "tables" >>= Lean.Json.getArr?).toOption
  guard (doc == Lean.Json.mkObj [("tables",.arr tables)])
  let rows ← tables.mapM fun t => do
    let cs ← (t.getObjVal? "columns" >>= Lean.Json.getArr?).toOption
    let cols ← cs.mapM fun c => do
      let obj ← c.getObj?.toOption
      guard (obj.get? "primaryKey" == some (.bool false) && obj.get? "unique" == some (.bool false))
      return Lean.Json.obj ((obj.erase "primaryKey").erase "unique")
    return t.setObjVal! "columns" (.arr cols)
  let input := (doc.setObjVal! "tables" (.arr rows)).compress
  guard (SuppliedAbsentCall.definitionInput input)
  let before ← (Advanced.decodeCatalogJson schema).toOption
  let after ← (Advanced.decodeCatalogJson input).toOption
  guard (before == after)
  return input

private def command? (r : Routine) : Option Advanced.Statement :=
  match r.body with
  | .quotedCommands [.materialization d] => some (.materialization d)
  | .quotedCommands [.queryInto c] => some (.queryInto c)
  | _ => none

private def supported (r : Routine) (d : RoutineDeclaration) : Bool :=
  InitialFamilyRegistration.agrees r d && r.name == d.name && d.languages == ["sql"] &&
    !d.isWindow && !r.replace && r.schema.all (· == "public") && r.arguments.isEmpty &&
    r.properties.isEmpty && r.defaults.isEmpty && headerSupported r && bodyAccessSupported r &&
    (r.result == .voidFunction || r.result == .scalar ⟨.int,[]⟩)

structure Analysis (schema : String) (r : Routine) (text : String) where
  input : String
  normalized : normalize? schema = some input
  stmt : Advanced.Statement
  single : command? r = some stmt
  script : PostgresScript.Parsed text
  clean : PostgresGrammar.ReductionErrors.first script.grammar.lexical.pieces script.grammar.fragmentTree = none
  bound : (script.statements.map (·.ast) == [stmt]) = true
  raw : StatementContract.rawDefinitionError stmt = none
  tableAs : SuppliedTableAs.Certificate input stmt
  ordinary : tableAs.request.materialized = false
  last : Option (List OutputColumn)
  analyzed : QueriesValid .basicV37 tableAs.snapshot.catalog r [.query tableAs.request.query] last

private def analyze? (schema : String) (r : Routine) (text : String) : Option (Analysis schema r text) := do
  let some ⟨input,normalized⟩ := (normalize? schema).attach | none
  let some ⟨stmt,single⟩ := (command? r).attach | none
  let script ← (PostgresScript.parse text).toOption
  if ok : PostgresGrammar.ReductionErrors.first script.grammar.lexical.pieces script.grammar.fragmentTree = none ∧
      (script.statements.map (·.ast) == [stmt]) = true ∧ StatementContract.rawDefinitionError stmt = none then
    let c ← SuppliedTableAs.check? input stmt
    if ordinary : c.request.materialized = false then
      let q ← (checkQueries 1024 .basicV37 c.snapshot.catalog r [.query c.request.query]).toOption
      return ⟨input,normalized,stmt,single,script,ok.1,ok.2.1,ok.2.2,c,ordinary,q.val,q.property⟩
  none

def mismatch : SelectContract.Diagnostic :=
  ⟨"postgresql.42P13","CREATE TABLE AS cannot supply a scalar SQL function result"⟩

private def Validated (schema : String) (r : Routine) (text : String) : Prop :=
  Nonempty (Analysis schema r text) ∧ queryResult r.result none = true

private def validate {schema r text} (a : Analysis schema r text) (stored : String) :
    Except SelectContract.Failure (Option (PLift (Validated schema r stored))) := do
  if same : stored = text then
    if ok : queryResult r.result none = true then return some ⟨⟨⟨same.symm ▸ a⟩,ok⟩⟩
    throw (.invalid mismatch)
  return none

inductive Registration {schema r text} (a : Analysis schema r text) (d : RoutineDeclaration) :
    Option SelectContract.Diagnostic → Type where
  | accepted (ok : queryResult r.result none = true)
      (reg : Registered (InitialCatalog.creation? d) d (Validated schema r))
      (stored : reg.certificate.row.source = text)
      (stock : reg.certificate.row.schema = "public" ∧ reg.certificate.row.language = 14 ∧
        reg.certificate.lang.validator = 2248 ∧ reg.before.checkFunctionBodies = true ∧
        reg.certificate.row.args = [] ∧ reg.certificate.row.result = 2278 ∧ reg.certificate.row.setResult = false) :
      Registration a d none
  | denied (bad : queryResult r.result none = false)
      (rejected : checkWithValidator (InitialCatalog.creation? d) d [] 1024
        (Validated schema r) (validate a) = .error (.invalid mismatch)) :
      Registration a d (some mismatch)

structure Certificate (schema source : String) (r : Routine) where
  parsed : Advanced.parse source = .ok (.routine r)
  header : RoutineDeclaration
  extracted : Advanced.quotedRoutineHeader? source = some header
  aligned : supported r header = true
  text : String
  literal : PostgresScript.quotedBody? source = some text
  body : Analysis schema r text
  issue : Option SelectContract.Diagnostic
  proof : Registration body header issue

def check? (schema source : String) (r : Routine) (parsed : Advanced.parse source = .ok (.routine r)) :
    Option (Certificate schema source r) := do
  let some ⟨d,extracted⟩ := (Advanced.quotedRoutineHeader? source).attach | none
  if aligned : supported r d = true then
    let some ⟨text,literal⟩ := (PostgresScript.quotedBody? source).attach | none
    let a ← analyze? schema r text
    match checked : checkWithValidator (InitialCatalog.creation? d) d [] 1024 (Validated schema r) (validate a) with
    | .ok reg =>
      let row := reg.certificate.row
      if h : queryResult r.result none = true ∧ row.source = text ∧ row.schema = "public" ∧
          row.language = 14 ∧ reg.certificate.lang.validator = 2248 ∧ reg.before.checkFunctionBodies = true ∧
          row.args = [] ∧ row.result = 2278 ∧ row.setResult = false then
        return ⟨parsed,d,extracted,aligned,text,literal,a,none,.accepted h.1 reg h.2.1 h.2.2⟩
      none
    | .error (.invalid issue) =>
      if h : queryResult r.result none = false ∧ issue = mismatch then
        return ⟨parsed,d,extracted,aligned,text,literal,a,_,.denied h.1 (by rw [checked,h.2])⟩
      none
    | _ => none
  none

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  routine : Routine
  proof : Certificate schema source routine

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok (.routine r) => return ⟨grammar,actions,r,← check? schema source r parsed⟩
    | _ => none
  else none

end SQLean.SuppliedUtilityFunction
