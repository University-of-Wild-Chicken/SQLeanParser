import SQLean.InitialCatalog.Functions
import SQLean.GroupingContract
import SQLean.OrderedAggregateContract
import SQLean.AggregateProjection
import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson

/-! Analysis with user-supplied tables. Aggregate derivations carry the
catalog through every SELECT level. A stock call projects an independent
signature only when its positional arity selects a unique inventory row.
No rejection is inferred from a missing function or a missing table. -/
namespace SQLean.SuppliedAnalysis
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-analysis-v0.1"

def conditions := [
  "The table descriptors and visible aliases match the supplied tables. The selected pg_catalog names and arities have their stock PostgreSQL 16.15 candidates, with no competing visible overloads.",
  "The selected built-in types, operators, casts, input functions and collations have stock definitions. This describes parse analysis in UTF8. Execution, permissions and planning are external."]

/-- Only a direct call or a single range function can use the independent
function rule. Named relations require a source derivation instead. -/
def site? (q : Advanced.Query) : Option (Name × Nat) := do
  let .select s := q.body | none
  match s.source with
  | none =>
    let [.expression (.call path args) _] := s.items | none
    return (← builtinName path,args.length)
  | some (.rangeFunction (.call path args) ..) => return (← builtinName path,args.length)
  | _ => none

structure Binding (q : Advanced.Query) where
  call : InitialCatalog.Functions.Certificate q
  signature : InitialCatalog.FunctionInventory.Signature
  arity : Nat
  site : site? q = some (signature.name,arity)
  unique : InitialCatalog.Functions.candidates signature.name arity = [signature]
  oid : signature.oid = call.result.oid
  set : signature.returnsSet = call.result.returnsSet

theorem Binding.onlyCandidate (b : Binding q)
    (h : p ∈ InitialCatalog.Functions.candidates b.signature.name b.arity) :
    p.oid = b.call.result.oid ∧ p.returnsSet = b.call.result.returnsSet := by
  rw [b.unique, List.mem_singleton] at h
  exact h.symm ▸ And.intro b.oid b.set

def bind? (q : Advanced.Query) : Option (Binding q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  let c ← InitialCatalog.Functions.check? q
  match site : site? q with
  | some (n,a) =>
    match unique : InitialCatalog.Functions.candidates n a with
    | [p] =>
      if named : p.name = n then
        if oid : p.oid = c.result.oid then
          if rs : p.returnsSet = c.result.returnsSet then
            return ⟨c,p,a,by rw [named]; exact site,by rw [named]; exact unique,oid,rs⟩
      none
    | _ => none
  | _ => none

inductive Result where
  | projected (columns : List OutputColumn)
  | explained (columns : List ExplainContract.PlanColumn)
  | call (columns : List OutputColumn) (oid : Nat) (returnsSet : Bool)
  | rejected (state detail : String)

private def grouped : GroupingContract.Result → Result
  | .projected cols => .projected cols
  | .explained cols => .explained cols
  | .rejected bad => .rejected bad.sqlstate bad.detail

private def levels : OrderedAggregateContract.Result → Result
  | .projected cols => .projected cols
  | .explained cols => .explained cols
  | .rejected bad => .rejected bad.sqlstate bad.detail

private def projection : AggregateProjection.Result → Result
  | .projected cols => .projected cols
  | .explained cols => .explained cols

inductive Statement (tables : Catalog) : Advanced.Statement → Result → Prop where
  | masks (derivation : GroupingContract.StatementValidIn tables stmt r) :
      Statement tables stmt (grouped r)
  | aggregates (derivation : OrderedAggregateContract.StatementValidIn tables stmt r) :
      Statement tables stmt (levels r)
  | scalar (derivation : AggregateProjection.StatementValidIn tables stmt r) :
      Statement tables stmt (projection r)
  | builtin (b : Binding q) :
      Statement tables (.query q) (.call b.call.result.columns b.signature.oid b.signature.returnsSet)

def analyze? (tables : Catalog) (stmt : Advanced.Statement) :
    Option {r // Statement tables stmt r} := do
  if let some c := OrderedAggregateContract.statementIn? tables stmt then return ⟨_,.aggregates c.property⟩
  if let some c := GroupingContract.statementIn? tables stmt then return ⟨_,.masks c.property⟩
  if let some c := AggregateProjection.statementIn? tables stmt then return ⟨_,.scalar c.property⟩
  match eq : stmt with
  | .query q =>
    let b ← bind? q
    return ⟨_,eq.symm ▸ Statement.builtin b⟩
  | _ => none

structure Certificate (stmt : Advanced.Statement) where
  tables : Catalog
  environment : EnvironmentEvidence .basicV37 tables []
  result : Result
  proof : Statement tables stmt result

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate stmt) := do
  guard (PLpgSQL.LocalValue.tablesOnly schema)
  let tables ← (Advanced.decodeCatalogJson schema).toOption
  let .ok env := checkEnvironment .basicV37 tables [] | none
  let c ← analyze? tables stmt
  return ⟨tables,env.down,c.val,c.property⟩

def applies (code : String) : Bool :=
  ["aggregate","aggregate_query","aggregate_item","aggregate_arithmetic","aggregate_signature",
    "function_signature","group_by","group_key","group_key_binding","pg_scalar_operands",
    "table_function_descriptor","cast_type"].contains code

end SQLean.SuppliedAnalysis
