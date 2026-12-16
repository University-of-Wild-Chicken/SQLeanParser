import SQLean.PLpgSQL.Checker
import SQLean.RoutineContract.Spec
import SQLean.InitialCatalog.CatalogSelect

/-! First execution of PERFORM. A scalar function without RETURN only
falls through when its preceding expression actually completes. -/
namespace SQLean.PLpgSQL.ScalarQueries
open Advanced SelectContract

inductive Result where
  | divisionByZero | overflow | missingReturn
  deriving Repr, BEq

def Result.diagnostic : Result → Diagnostic
  | .divisionByZero => ⟨"postgresql.22012","The int4 division in PERFORM has a zero divisor"⟩
  | .overflow => ⟨"postgresql.22003","The int4 operation in PERFORM overflows"⟩
  | .missingReturn => ⟨"postgresql.2F005","The scalar function ends after PERFORM without a RETURN"⟩

/-- Both operands are nonnegative int4 tokens. The minimum-int divided
by minus one case and negative literals require separate token rules. -/
inductive Arithmetic : BinOp → Nat → Nat → Result → Prop where
  | add : Arithmetic .add x y (if x+y > 2147483647 then .overflow else .missingReturn)
  | mul : Arithmetic .mul x y (if x*y > 2147483647 then .overflow else .missingReturn)
  | div : Arithmetic .div x y (if y = 0 then .divisionByZero else .missingReturn)

private def arithmetic? (x y : Nat) : (op : BinOp) → Option {o // Arithmetic op x y o}
  | .add => some ⟨_,.add⟩
  | .mul => some ⟨_,.mul⟩
  | .div => some ⟨_,.div⟩
  | _ => none

/-- The application table snapshot alone does not establish the visibility
or accessibility of a PostgreSQL catalog table. Require either initial
catalog resolution or an explicit name/attribute and built-in OID witness. -/
def relationFacts : Lean.Json := Lean.Json.mkObj [
  ("schema","pg_catalog"),("table","pg_class"),("oid",Lean.toJson 1259),
  ("visible",Lean.toJson true),("readable",Lean.toJson true),
  ("attribute","relkind"),("number",Lean.toJson 17),("typeOid",Lean.toJson 18),
  ("countOid",Lean.toJson 2803),("equalityOid",Lean.toJson 92)]

private def supplied (source : Option String) (catalog : Bool) : Bool := Id.run do
  let some raw := source | return true
  let .ok obj := Lean.Json.parse raw | return false
  let empty : Lean.Json := Lean.Json.mkObj [("tables",Lean.Json.arr #[])]
  if !catalog then return obj == empty || obj == Lean.Json.mkObj []
  return obj == empty.setObjVal! "plpgsqlCatalogCount" relationFacts

private def groupedCount (schema : Option Name) : Advanced.Query :=
  { body := .select {items := [.expression .countAll none], source := some (.table "pg_class" none [] schema), groupBy := [.column none "relkind" none]} }

inductive FirstUse (source : Option String) : PLProgram → Result → Prop where
  | calculation (bound : a ≤ 2147483647 ∧ b ≤ 2147483647)
      (scope : supplied source false = true) (operation : Arithmetic op a b result)
      (typed : Compiled .basicV37 {} initialLocals (.perform (.binary op (.literal (.int a)) (.literal (.int b))) .done)) :
      FirstUse source (.perform (.binary op (.literal (.int a)) (.literal (.int b))) .done) result
  | catalog (shape : (q == groupedCount none || q == groupedCount (some "pg_catalog")) = true)
      (visible : supplied source true = true)
      (query : InitialCatalog.CatalogSelect.Certificate q) (valid : query.result.isOk = true) :
      FirstUse source (.performRows q .done) .missingReturn

def eligible (r : Routine) : Bool :=
  r.arguments.isEmpty && r.defaults.isEmpty && r.properties.isEmpty &&
    r.schema.all (· == "public") && r.result == .scalar ⟨.int,[]⟩ && RoutineContract.headerSupported r

structure Certificate (r : Routine) (source : Option String) where
  header : eligible r = true
  block : PLProgram
  language : r.body = .plpgsql block
  result : Result
  execution : FirstUse source block result

private def first? (source : Option String) : (p : PLProgram) → Option {o // FirstUse source p o}
  | .perform (.binary op (.literal (.int a)) (.literal (.int b))) .done => do
    if h : a ≤ 2147483647 ∧ b ≤ 2147483647 ∧ supplied source false = true then
      let operation ← arithmetic? a b op
      let typed ← (checkCompiled .basicV37 {} 128 initialLocals
        (.perform (.binary op (.literal (.int a)) (.literal (.int b))) .done)).toOption
      return ⟨_,.calculation ⟨h.1,h.2.1⟩ h.2.2 operation.property typed.down⟩
    else none
  | .performRows q .done => do
    if ok : supplied source true = true then
      let query ← InitialCatalog.CatalogSelect.check? q
      if valid : query.result.isOk = true then
        if shape : (q == groupedCount none || q == groupedCount (some "pg_catalog")) = true then
          return ⟨_,.catalog shape ok query valid⟩
        none
      else none
    else none
  | _ => none

def check? (r : Routine) (source : Option String) : Option (Certificate r source) := do
  if ok : eligible r = true then
    match language : r.body with
    | .plpgsql p =>
      let a ← first? source p
      return ⟨ok,p,language,a.val,a.property⟩
    | _ => none
  else none

def Certificate.fields {r source} (c : Certificate r source) : List (String × Lean.Json) :=
  let grouped := c.block matches .performRows ..
  [("controlStage",Lean.toJson "function-invocation"),("performSource",Lean.toJson (if grouped then "catalog-count" else "int4")),
   ("performCompleted",Lean.toJson (c.result == .missingReturn))] ++
    (if grouped then [("catalogCount",relationFacts)] else [])

def conditions := [
  "First call after successful installation in stock PostgreSQL 16.15 with no hooks, no conflicting overloads and sufficient resources.",
  "Catalog COUNT requires a visible and readable pg_catalog.pg_class with the stock relkind attribute and built-in count and equality OIDs."]

end SQLean.PLpgSQL.ScalarQueries
