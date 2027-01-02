import SQLean.SuppliedCursorCall
import SQLean.CursorContract.OpeningJson
import SQLean.CallContract.Checker
import SQLean.CallContract.Json
import SQLean.PostgresGrammar.RoutineBody

/-! Conditional DECLARE after resolving a registered SQL function in LIMIT.
This is a separate judgment. The stock cursor child does not bind user
functions. Keep the caller, stored definition and literal child distinct. -/
namespace SQLean.SuppliedCursorLimit
open Advanced SelectContract CursorContract
open SuppliedCursorCall (LimitCall)
open Lean (Json toJson)

def bodyQuery : Advanced.Query :=
  {body := .select {items := [.expression (.parameter (.numbered 1)) none]},
   limit := some (.literal (.int 1))}

def helper (name : Name) : Routine :=
  ⟨name,some "public",[⟨none,⟨.int,[]⟩,.input⟩],.scalar ⟨.int,[]⟩,
    .quoted [.query bodyQuery],false,[.volatility "stable"],[],[],[]⟩

/-- A SELECT with no range or filter projects one row. LIMIT takes a
prefix of that row sequence. Nothing here follows from STABLE alone. -/
def rows? (value : Nat) : Advanced.Query → Option (List Nat)
  | ⟨.select ⟨[.expression (.parameter (.numbered 1)) none],none,none,[],none,false,[]⟩,
      [],false,[],some (.literal (.int count)),none,[],false⟩ => some ([value].take count)
  | _ => none

theorem oneResult (value : Nat) : rows? value bodyQuery = some [value] := rfl

private def sameQuery? (q : Advanced.Query) : Option (PLift (q = bodyQuery)) := do
  match shape : q with
  | ⟨.select ⟨[.expression (.parameter (.numbered 1)) none],none,none,[],none,false,[]⟩,
      [],false,[],some (.literal (.int 1)),none,[],false⟩ => return ⟨shape⟩
  | _ => none

private def sameHelper? (name : Name) (r : Routine) : Option (PLift (r = helper name)) := do
  match shape : r with
  | ⟨n,some "public",[⟨none,⟨.int,[]⟩,.input⟩],.scalar ⟨.int,[]⟩,
      .quoted [.query q],false,[.volatility "stable"],[],[],[]⟩ =>
    let ⟨eq⟩ ← sameQuery? q
    if same : n = name then return ⟨by simp only [shape,eq,same,helper]⟩
    none
  | _ => none

structure CheckedSource (src : String) (stmt : Advanced.Statement) where
  syntaxTree : PostgresGrammar.Parsed src
  raw : PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree = none
  parsed : Advanced.parse src = .ok stmt

private def checked? (src : String) (stmt : Advanced.Statement)
    (parsed : Advanced.parse src = .ok stmt) : Option (CheckedSource src stmt) := do
  let tree ← (PostgresGrammar.parse src).toOption
  if h : PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree = none then
    return ⟨tree,h,parsed⟩
  none

structure Stored (name src : String) where
  definition : CheckedSource src (.routine (helper name))
  literal : String
  extracted : PostgresGrammar.quotedRoutineLiteral? src = some literal
  body : CheckedSource literal (.query bodyQuery)

private def stored? (name src : String) : Option (Stored name src) := do
  match outer : Advanced.parse src, quoted : PostgresGrammar.quotedRoutineLiteral? src with
  | .ok (.routine r), some literal =>
    let ⟨same⟩ ← sameHelper? name r
    let definition ← checked? src (.routine (helper name)) (by rw [outer,same])
    match inner : Advanced.parse literal with
    | .ok (.query q) =>
      let ⟨eq⟩ ← sameQuery? q
      return ⟨definition,literal,quoted,← checked? literal (.query bodyQuery) (by rw [inner,eq])⟩
    | _ => none
  | _,_ => none

/-- No partial session, extra metadata or custom search path may be
forgotten. Validate nested table fields using the existing table whitelist.
The complete original schema is used for both independent decoders below. -/
def ordinary (schema : String) : Bool := Id.run do
  let .ok obj := (Json.parse schema).bind Json.getObj? | return false
  let some tables := obj.get? "tables" | return false
  return obj.size == 2 && obj.contains "routineRegistry" &&
    SuppliedAbsentCall.definitionInput (Json.mkObj [("tables",tables)]).compress

def Visible (tabs : Catalog) (f : LimitCall) : Prop :=
  SuppliedView.ordinary tabs = true ∧ tabs.all (·.exposeUnqualified) = true ∧
  (tabs.map CatalogTable.name).Nodup ∧ f.schema.all (· == "public") = true ∧
  RoutineContract.exactIdentifier f.callee = true ∧ f.callee.startsWith "_" = false ∧
  f.callee ∉ InitialCatalog.routineNames ∧ f.callee ∉ InitialCatalog.catalogNames ∧
  f.callee ∉ tabs.map CatalogTable.name

instance (tabs f) : Decidable (Visible tabs f) := by unfold Visible; infer_instance

def args (f : LimitCall) : List Advanced.Expr := [.literal (.int f.argument)]

def inputs (f : LimitCall) := scalarInputs (args f) [some ⟨.int32,false⟩]

def child (d : CursorDeclaration) (f : LimitCall) : CursorDeclaration :=
  {d with query := {f.query with limit := some (.literal (.int f.argument))}}

structure Plan (schema : String) (d : CursorDeclaration) where
  form : LimitCall
  written : d.query = form.query
  blocked : form.Blocked
  plain : ordinary schema = true
  tables : Catalog
  catalog : Advanced.decodeCatalogJson schema = .ok tables
  visible : Visible tables form
  registry : CallContract.Registry
  source : String
  supplied : CallContract.decodeState schema = .ok (some (registry,[source]))
  publicOnly : registry.searchPath = ["public"] ∧ registry.dropConditions.isNone = true
  exactEntry : registry.definitions = [helper form.callee]
  installed : CallContract.RegistryValid .basicV37 tables registry
  stored : Stored form.callee source
  selected : CallContract.FunctionBinding registry [form.callee] (args form) (inputs form) (helper form.callee)
  opening : Opening.Plan .basicV37 tables [] (child d form)

theorem Plan.arguments (p : Plan schema d) :
    CallContract.ArgumentsValid .basicV37 p.tables [] (args p.form) (inputs p.form) [] :=
  .cons (arg := .literal (.int p.form.argument)) (args := []) (uses := []) (refs := [])
    (t := some ⟨.int32,false⟩) (inputs := []) (coll := .none)
    (by simp [CallContract.operand]) (.int p.blocked.1) (.atom (.int p.blocked.1) .int) .nil

theorem Plan.validated (p : Plan schema d) :
    RoutineContract.Certificate .basicV37 p.tables (helper p.form.callee) {registry := some p.registry} :=
  p.installed.definitions _ (by simp [p.exactEntry])

theorem Plan.bound (p : Plan schema d) :
    ∃ q, Advanced.parse p.stored.literal = .ok (.query q) ∧
      rows? p.form.argument q = some [p.form.argument] ∧
      (child d p.form).query = {d.query with limit := some (.literal (.int p.form.argument))} :=
  ⟨bodyQuery,p.stored.body.parsed,oneResult _,by simp only [child,p.written]⟩

/-- The requirements belong to the certified literal child. The original
declaration is retained as the source of the registered application. -/
theorem Plan.report_exact (p : Plan schema d) (live : s.transaction ≠ .failed)
    (before : StateValid .basicV37 p.tables s) :
    (Requirements.opening p.opening.definition).val.allows s ↔
      Nonempty (CursorContract.Certificate .basicV37 p.tables [] (some s) (.declare (child d p.form))) :=
  p.opening.report_exact live before

theorem Plan.noStock (p : Plan schema d) :
    ¬ DefinitionValid profile tabs params d output :=
  fun h => LimitCall.noChild p.blocked p.written h.child

private def resolve? (schema : String) (d : CursorDeclaration) (f : LimitCall)
    (written : d.query = f.query) : Option (Plan schema d) := do
  if ok : f.Blocked ∧ ordinary schema = true then
    match catalog : Advanced.decodeCatalogJson schema, supplied : CallContract.decodeState schema with
    | .ok tabs, .ok (some (reg,[src])) =>
      if scope : Visible tabs f ∧ reg.searchPath = ["public"] ∧ reg.dropConditions.isNone = true then
        match defs : reg.definitions with
        | [entry] =>
          let ⟨same⟩ ← sameHelper? f.callee entry
          let stored ← stored? f.callee src
          let installed ← (CallContract.checkRegistry .basicV37 tabs reg 1024).toOption
          let selected ← (CallContract.resolveFunction reg [f.callee] (args f) (inputs f)).toOption
          let ⟨picked⟩ ← sameHelper? f.callee selected.val
          let opening ← Opening.plan? .basicV37 tabs [] 1024 (child d f)
          return ⟨f,written,ok.1,ok.2,tabs,catalog,scope.1,reg,src,supplied,scope.2,
            by rw [defs,same],installed.down,stored,picked ▸ selected.property,opening⟩
        | _ => none
      else none
    | _,_ => none
  else none

def check? (schema : String) (d : CursorDeclaration) : Option (Plan schema d) := do
  match shape : d.query with
  | ⟨.select ⟨[.all none none],some (.table table alias cols ns),none,[],none,false,[]⟩,
      [],false,[],some (.call [fn] [.literal (.int n)]),none,[],false⟩ =>
    resolve? schema d ⟨table,alias,cols,ns,fn,n⟩ shape
  | _ => none

def profileName := "sqlean-pg16-supplied-cursor-limit-v0.1"

def conditions := Opening.conditions ++ [
  "The supplied public SQL function is installed and executable with the exact registered signature and body. Stock pg_catalog precedes public, with no shadowing or catalog changes.",
  "The opening requirements and effect apply to the literal-bound cursor after the registered STABLE function returns its single integer argument. No session is assumed."]

def Plan.fields {schema d} (p : Plan schema d) (column : OutputColumn → Json) : List (String × Json) :=
  [("staticContract",(Requirements.opening p.opening.definition).val.report column),
   ("cursorEffect",Opening.effect (child d p.form)),
   ("registeredLimit",Json.mkObj [
     ("declaration",toJson (renderPostgres (.cursor (.declare d)))),
     ("literalChild",toJson (renderPostgres (.cursor (.declare (child d p.form))))),
     ("schema","public"),("name",toJson p.form.callee),("argumentOid",toJson 23),("resultOid",toJson 23),
     ("definition",toJson p.source),("body",toJson p.stored.literal),("volatility","stable"),
     ("argument",toJson p.form.argument),("limit",toJson p.form.argument)])]

end SQLean.SuppliedCursorLimit
