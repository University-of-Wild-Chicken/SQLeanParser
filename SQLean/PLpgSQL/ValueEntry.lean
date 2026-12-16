import SQLean.InitialCatalog.SignatureObligation
import SQLean.PLpgSQL.BodyEffects
import SQLean.RoutineContract.Spec

/-! Conditional entry for routines using external domains or arrays of
a named row type. Registration, type resolution and evaluation of the
domain's own CHECK expressions are kept separate from the assignment
sequence. All the facts below assume ordinary non-STRICT execution. -/
namespace SQLean.PLpgSQL.ValueEntry
open Advanced InitialCatalog LanguageRoutineContract RoutineContract
open Lean (Json toJson)

inductive Form where
  | text
  | integer
  | pair
  | overwrite

def Form.plan : Form → BodyTransfer.DomainPlan
  | .text => .text
  | .integer => .integer
  | .pair => .integerPair
  | .overwrite => .orderedPair

def Form.baseOid : Form → Nat
  | .text => 25
  | .integer => 23
  | .pair | .overwrite => 1007

def Form.inputs : Form → List Nat
  | .text => [25]
  | .integer => [23]
  | .pair => [23,23]
  | .overwrite => [23,23,23]

def Form.Value : Form → Type
  | .text => Option String
  | .integer => Option Int
  | .pair | .overwrite => Option (List (Option Int))

def Form.Args : Form → Type
  | .text => Option String
  | .integer => Option Int
  | .pair => Option Int × Option Int
  | .overwrite => Option Int × Option Int × Option Int

/-- The final write is also the value at RETURN. NULL initialization
is an assignment to a domain variable. The direct cast has no local. -/
def writes : (p : Form) → p.Args → List p.Value × p.Value
  | .text, v => ([],v)
  | .integer, v => ([none],v)
  | .pair, (a,b) => ([none],some [a,b])
  | .overwrite, (a,b,c) => ([none,some [a,b]],some [a,c])

/-- A check returns no error for TRUE or SQL UNKNOWN. The caller supplies
the first diagnostic, including any NOT NULL failure. -/
def assign {α : Type} (check : α → Option String) (last : α) :
    List α → Except String α
  | [] => match check last with
    | some code => .error code
    | none => .ok last
  | v :: vs => match check v with
    | some code => .error code
    | none => assign check last vs

theorem assigned {α : Type} (check : α → Option String) (last result : α) (vs : List α) :
    assign check last vs = .ok result ↔
      last = result ∧ ∀ v ∈ vs ++ [last], check v = none := by
  induction vs with
  | nil => cases h : check last <;> simp [assign,h]
  | cons v vs ih =>
    cases h : check v <;> simp [assign,h,ih,or_imp,forall_and]

def run (p : Form) (check : p.Value → Option String) (args : p.Args) : Except String p.Value :=
  assign check (writes p args).2 (writes p args).1

theorem firstFailure {α : Type} (check : α → Option String) (last : α)
    (before : List α) (v : α) (after : List α) (code : String)
    (ok : ∀ a ∈ before, check a = none) (bad : check v = some code) :
    assign check last (before ++ v :: after) = .error code := by
  induction before with
  | nil => simp [assign,bad]
  | cons a rest ih =>
    simp only [List.cons_append,assign,ok a (by simp)]
    exact ih (fun x mem => ok x (by simp [mem]))

/-- Specialize the general ordering to the CHECK in the array regression.
Even if the final array would satisfy the predicate, the first write
can still prevent the cell assignment. -/
def increasing : Form.overwrite.Value → Option String
  | some [a,b] => if BodyTransfer.ordered a b then none else some "23514"
  | _ => none

theorem sortedPair (a b c : Option Int) :
    run .overwrite increasing (a,b,c) =
      (BodyTransfer.replace a b c).map some := by
  rw [BodyTransfer.replace_exact]
  cases h : BodyTransfer.ordered a b <;> cases k : BodyTransfer.ordered a c <;>
    simp [run,writes,assign,increasing,h,k] <;> rfl

structure Domain (source : String) (r : Routine) where
  failed : SignatureObligation.Rejected source r true
  body : BodyTransfer.DomainProof r
  form : Form
  shape : body.plan = form.plan
  declared : (r.result == .scalar ⟨.named none body.target,[]⟩) = true
  absent : typeOid failed.initial ⟨.named none body.target,[]⟩ = .error (.sql "42704")

/-- Binding to the replacement catalog needs the same input and result
OIDs as the body. Domain base and constraints are supplied by the caller. -/
structure Binding {source r} (d : Domain source r) (catalog : State) where
  oid : Nat
  result : typeOid catalog ⟨.named none d.body.target,[]⟩ = .ok oid
  resolved : signature catalog d.failed.decl = .ok (d.form.inputs,oid,false)
  base : Nat
  sameBase : base = d.form.baseOid
  check : d.form.Value → Option String

theorem Binding.returned {source r catalog} {d : Domain source r} (b : Binding d catalog)
    (args : d.form.Args) (result : d.form.Value) :
    run d.form b.check args = .ok result ↔
      (writes d.form args).2 = result ∧
      ∀ v ∈ (writes d.form args).1 ++ [(writes d.form args).2], b.check v = none :=
  assigned _ _ _ _

def domain? (source : String) (r : Routine) : Option (Domain source r) := do
  let failed ← SignatureObligation.refusal? source r true
  let body ← BodyTransfer.domainProof? r
  if declared : r.result == .scalar ⟨.named none body.target,[]⟩ then
    match absent : typeOid failed.initial ⟨.named none body.target,[]⟩ with
    | .error (.sql "42704") =>
      match shape : body.plan with
      | .text => return ⟨failed,body,.text,shape,declared,absent⟩
      | .integer => return ⟨failed,body,.integer,shape,declared,absent⟩
      | .integerPair => return ⟨failed,body,.pair,shape,declared,absent⟩
      | .orderedPair => return ⟨failed,body,.overwrite,shape,declared,absent⟩
      | _ => none
    | _ => none
  else none

structure Slices (r : Routine) where
  body : BodyEffects.StreamProof r
  element : Name
  shape : body.plan = .slices element
  generic : arrayPolymorphic r = true
  behavior : FunctionBehavior
  legal : functionBehavior r = .ok behavior
  noTrigger : triggerKind? r = none
  noOutput : outputArgs r = []
  result : r.result = .voidFunction

/-- The polymorphic caller can establish the context exactly when the
array and element identities resolve to a supported descriptor. Compiling
the declaration of the named local also needs its type in the search path. -/
theorem Slices.context {r} (s : Slices r) (catalog : Catalog) (caller : Caller) :
    (∃ ctx, plContext? r catalog caller = some ctx) ↔
    (∃ cols, (caller.arrayInvocation >>= ArrayInvocation.descriptor?) = some cols) := by
  cases h : caller.arrayInvocation >>= ArrayInvocation.descriptor? <;>
    simp [plContext?, withPLInputs, plResults?, s.generic, s.legal, s.noTrigger,
      s.noOutput, s.result, h, Except.toOption]

def slices? (r : Routine) : Option (Slices r) := do
  let body ← BodyEffects.streamProof? r
  match shape : body.plan, legal : functionBehavior r, nt : triggerKind? r,
      no : outputArgs r, result : r.result with
  | .slices t, .ok behavior, none, [], .voidFunction =>
    if h : arrayPolymorphic r then
      return ⟨body,t,shape,h,behavior,legal,nt,no,result⟩
    none
  | _,_,_,_,_ => none

def report? (source : String) (stmt : Advanced.Statement) : Option Json := do
  let .routine r := stmt | none
  let common : List (String × Json) := [("stage","on-entry"),("invocation","unresolved"),
    ("conditions",toJson ["Stock PostgreSQL 16.15 PL/pgSQL, default search path and unshadowed built-ins.",
      "Requires successful registration and compilation with the indicated external types. The supplied input values, privileges and execution resources are external."])]
  if let some d := domain? source r then
    let steps : List String := match d.form with
      | .text => ["argument-1"]
      | .integer => ["null","argument-1"]
      | .pair => ["null","array[1,2]"]
      | .overwrite => ["null","array[1,2]","array[1,3]"]
    return Json.mkObj (common ++ [("kind",toJson "domain-entry"),("domain",toJson d.body.target),
      ("baseOid",toJson d.form.baseOid),("inputOids",toJson d.form.inputs),("writes",toJson steps),
      ("obligations",toJson ["Supply the named domain of the indicated base without a default or typmod conversion. Its base values retain their representation.",
        "Supply a deterministic domain check on each write. The first failure stops evaluation. Otherwise RETURN yields the last value. Array indices in the write list denote argument positions."])])
  let s ← slices? r
  return Json.mkObj (common ++ [("kind",toJson "slice-entry"),("arrayElement",toJson s.element),("slice",1),
    ("obligations",toJson ["The named composite type and its array are visible. The supplied array descriptor resolves to that same type.",
      "Supply a non-null array with at least one dimension and printable values. The NOTICE operations on last-dimension slices must succeed."])])

end SQLean.PLpgSQL.ValueEntry
