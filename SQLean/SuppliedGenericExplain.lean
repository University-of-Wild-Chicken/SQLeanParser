import SQLean.SuppliedIdentityPlan

/-! In a generic plan the parser can assign a type to an external
parameter. An ordinary SELECT or an explicitly supplied environment
continues to use its own parameter bindings. -/
namespace SQLean.SuppliedGenericExplain
open Advanced SelectContract

def params : SelectContract.ParameterEnv := [⟨1,⟨.int,[]⟩,true⟩]

/-- The only occurrence of $1 is the unknown operand of int4 equality.
Require the actual column, independently of the proposed parameter type.
In particular, successful coercion to a wider type is insufficient. -/
def inferred (tables : Catalog) (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.expression (.column none _ none) _],some (.table t none [] none),
    some (.binary .eq (.column none key none) (.parameter (.numbered 1))),[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | return false
  let [table] := tables.filter (·.matchesReference t none) | return false
  let [col] := table.columns.filter (·.name == key) | return false
  return RoutineContract.routineType col.type == some .int32

structure Generic (tables : Catalog) (opts : List ExplainOption) (q : Advanced.Query) where
  enabled : explainFlag opts .genericPlan = true
  binding : inferred tables q = true
  plan : ExplainContract.Certificate .basicV37 tables params (.explain opts q)

def analyze? (tables : Catalog) (opts : List ExplainOption) (q : Advanced.Query) :
    Option (Generic tables opts q) := do
  if h : explainFlag opts .genericPlan = true ∧ inferred tables q = true then
    return ⟨h.1,h.2,← (ExplainContract.check .basicV37 tables params opts q).toOption⟩
  none

structure Certificate (schema : String) (opts : List ExplainOption) (q : Advanced.Query) where
  tables : Catalog
  input : SuppliedAbsentCall.definitionInput schema = true
  decoded : (Advanced.decodeCatalogJson schema).toOption = some tables
  ordinary : SuppliedView.ordinary tables = true
  environment : EnvironmentEvidence .basicV37 tables []
  result : Generic tables opts q

def check? (schema : String) (opts : List ExplainOption) (q : Advanced.Query) :
    Option (Certificate schema opts q) := do
  guard (explainFlag opts .genericPlan)
  match decoded : (Advanced.decodeCatalogJson schema).toOption with
  | some tables =>
    if ok : SuppliedAbsentCall.definitionInput schema = true ∧ SuppliedView.ordinary tables = true then
      let env ← (checkEnvironment .basicV37 tables []).toOption
      return ⟨tables,ok.1,decoded,ok.2,env.down,← analyze? tables opts q⟩
    none
  | none => none

end SQLean.SuppliedGenericExplain
