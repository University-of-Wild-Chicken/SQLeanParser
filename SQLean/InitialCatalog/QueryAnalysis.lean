import SQLean.InitialCatalog.ExpressionInputs
import SQLean.InitialCatalog.RegistryInputs
import SQLean.InitialCatalog.StockCalls

/-! Conditional Parse/Describe judgments under the empty, stock PostgreSQL
catalog. The prior diagnostic selects which obligation to discharge. It
cannot supply the SQLSTATE or any output column. -/
namespace SQLean.InitialCatalog.QueryAnalysis
open Advanced SelectContract ExpressionInputs

def profileName := "sqlean-pg16-stock-query-analysis-v0.1"

inductive Rule where
  | registry | call | grouped | expression
  deriving DecidableEq

def Rule.name : Rule → String
  | .registry => "registry-input"
  | .call => "stock-call"
  | .grouped => "grouped-projection"
  | .expression => "expression-input"

def Rule.conditions (rule : Rule) : List String :=
  ["Independent PostgreSQL 16.15 Parse and Describe in postgres with UTF8, bootstrap role sqlean_test, default search path, unshadowed stock pg_catalog, no user objects, extensions beyond plpgsql, parameters or temporary namespace.",
   "The descriptor gives output names and type OIDs. Nullability is conservative. Execution, permissions, side effects, row data and runtime errors remain external."] ++
  match rule with
  | .registry => RegistryInputs.conditions
  | .call => StockCalls.conditions
  | .grouped => GroupedInputs.conditions
  | .expression => ExpressionInputs.conditions ++ ScalarOperators.conditions

def rules : String → List Rule
  | "cast_type" => [.registry]
  | "type_catalog_missing" => [.registry,.call]
  | "literal_input" => [.call,.expression,.registry]
  | "function_signature" => [.call,.expression,.grouped]
  | "aggregate_comparison" | "aggregate_signature" | "group_by" | "group_key"
  | "set_returning_select" => [.grouped]
  | "array_element_operator" | "catalog_concatenation" | "collation_environment"
  | "distinct_on" | "geometric_input" | "named_function_signature" | "namespace_alias"
  | "pg_scalar_operands" | "recursive_dependency" | "subscript_dimensions"
  | "table_function_call" | "table_function_descriptor" | "unknown_string_context" => [.expression]
  | _ => []

def Rule.analyze (reason : String) (q : Advanced.Query) : Rule → Option Result
  | .registry => RegistryInputs.evaluate q
  | .call => StockCalls.evaluate q
  | .grouped => GroupedInputs.evaluate q
  | .expression => ExpressionInputs.evaluate reason q

def derive (reason : String) (q : Advanced.Query) : Option (Rule × Result) :=
  (rules reason).findSome? fun rule =>
    (rule.analyze reason q).map (rule,·)

structure Certificate (reason : String) (q : Advanced.Query) where
  rule : Rule
  decision : Result
  selected : derive reason q = some (rule,decision)

theorem Certificate.unique (a b : Certificate reason q) :
    a.rule = b.rule ∧ a.decision = b.decision := by
  exact Prod.mk.inj (Option.some.inj (a.selected.symm.trans b.selected))

theorem Certificate.noProjection (a b : Certificate reason q)
    (h : a.decision = .error code) : b.decision ≠ .ok fields := by
  rw [← (a.unique b).2,h]
  nofun

private theorem found {rs : List Rule} {r : Rule} {out : Result} {reason : String}
    {q : Advanced.Query} (h : rs.findSome? (fun x =>
      (x.analyze reason q).map (x,·)) = some (r,out)) :
    r ∈ rs ∧ r.analyze reason q = some out := by
  induction rs with
  | nil => simp at h
  | cons head tail ih =>
    cases e : head.analyze reason q with
    | none =>
      simp [List.findSome?, e] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    | some z =>
      simp [List.findSome?, e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.mem_cons_self,e⟩

theorem Certificate.justified (c : Certificate reason q) :
    c.rule ∈ rules reason ∧ c.rule.analyze reason q = some c.decision :=
  found c.selected

def check? (reason : String) (q : Advanced.Query) : Option (Certificate reason q) :=
  match h : derive reason q with
  | some (rule,out) => some ⟨rule,out,h⟩
  | none => none

end SQLean.InitialCatalog.QueryAnalysis
