import SQLean.CursorContract.Spec
import SQLean.SuppliedAbsentCall
import SQLean.SuppliedDefinitionCalls
import SQLean.SuppliedView

/-! PostgreSQL binds a cursor's SELECT before requiring a transaction for a
non-holdable cursor. Failed transactions and existing portals retain their
own checks. Removing the cursor state leaves every routine and table intact. -/
namespace SQLean.SuppliedCursorCall
open Advanced

private def environment (schema : String) : Option String := do
  let obj ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (obj.size == 3 && obj.contains "tables" && obj.contains "routineRegistry")
  let s ← obj.get? "cursorState"
  let phase ← (s.getObjValAs? String "transaction").toOption
  guard (phase == "active" || phase == "idle")
  let ro ← (s.getObjValAs? Bool "readOnly").toOption
  guard (s == Lean.Json.mkObj [("transaction",Lean.toJson phase),("readOnly",Lean.toJson ro),("cursors",.arr #[])])
  return (Lean.Json.obj (obj.erase "cursorState")).compress

structure Refutation (schema : String) (decl : CursorDeclaration) where
  reduced : String
  phase : environment schema = some reduced
  plain : decl.into = none
  name : CursorContract.nameValid decl.name = true
  options : CursorContract.optionsValid decl = true
  missing : SuppliedAbsentCall.Refutation reduced decl.query

def check? (schema : String) (decl : CursorDeclaration) : Option (Refutation schema decl) := do
  let some ⟨reduced,h⟩ := (environment schema).attach | none
  if ok : decl.into = none ∧ CursorContract.nameValid decl.name = true ∧
      CursorContract.optionsValid decl = true then
    return ⟨reduced,h,ok.1,ok.2.1,ok.2.2,← SuppliedAbsentCall.check? reduced decl.query⟩
  none

/-! Without a portal inventory the caller cannot select a transaction or
assume that the name is free. In the following fragment no portal can
be opened at all. The SELECT has a single unqualified unary function in
LIMIT and the input supplies a closed, empty public routine registry. -/
open SelectContract CursorContract
open Lean (Json toJson)

structure LimitCall where
  table : Name
  alias : Option Name
  columns : List Name
  schema : Option Name
  callee : Name
  argument : Nat

namespace LimitCall
variable {f : LimitCall}

def source (f : LimitCall) : Advanced.From := .table f.table f.alias f.columns f.schema

def query (f : LimitCall) : Advanced.Query :=
  ⟨.select ⟨[.all none none],some f.source,none,[],none,false,[]⟩,
    [],false,[],some (.call [f.callee] [.literal (.int f.argument)]),none,[],false⟩

def request (f : LimitCall) : SuppliedAbsentCall.Request :=
  ⟨some f.source,⟨f.callee,[],[.literal (.int f.argument)],none⟩,false,.ordinary⟩

theorem requested (f : LimitCall) : SuppliedAbsentCall.request? f.query = some f.request := rfl

/-- The closed PostgreSQL inventory excludes an application name. We
also check the exact two ways that a plain call can be typed in the
cursor's own scalar judgment, independently of the inventory. -/
def Blocked (f : LimitCall) : Prop :=
  f.argument ≤ 2147483647 ∧ builtinName [f.callee] ≠ some "make_interval" ∧
  callSignature [f.callee] (scalarInputs [.literal (.int f.argument)] [some ⟨.int32,false⟩]) = none

instance (f : LimitCall) : Decidable f.Blocked := by
  unfold Blocked
  infer_instance

private theorem argumentType {n : Nat} (small : n ≤ 2147483647)
    (args : ExprListValidCore sub ps env scope [.literal (.int n)] ts uses) :
    ts = [some ⟨.int32,false⟩] := by
  cases args with
  | cons head tail =>
    cases tail
    cases head with
    | int => rfl
    | bigInt large => omega
    | numericInt large => omega
    | foldedInteger folded =>
      simp only [rawIntegerValue,Option.some.injEq] at folded
      cases folded
      have fits : -2147483648 ≤ Int.ofNat n ∧ Int.ofNat n ≤ 2147483647 := by
        change -2147483648 ≤ (n : Int) ∧ (n : Int) ≤ 2147483647
        omega
      rw [foldedIntegerType,ite_eq_left fits]

private theorem noExpression (bad : f.Blocked)
    (typed : ExprValidCore sub ps env scope (.call [f.callee] [.literal (.int f.argument)]) ty uses) :
    False := by
  cases typed with
  | foldedInteger folded => simp [rawIntegerValue] at folded
  | defaultCall _ callee => exact bad.2.1 callee
  | call args signature =>
    rw [argumentType bad.1 args,bad.2.2] at signature
    contradiction

private theorem noLimit (bad : f.Blocked)
    (page : PaginationValidCore sub p ps env (some (.call [f.callee] [.literal (.int f.argument)])) uses) :
    False := by
  cases page with
  | int8Input typed | present typed => exact noExpression bad typed

private theorem noQuery (bad : f.Blocked) (ok : QueryValid p ts ps env f.query out uses) : False := by
  cases ok with
  | basic _ _ _ _ _ _ _ _ _ _ _ limit => exact noLimit bad limit
  | recursiveWith ne => exact ne rfl

private theorem noSelect (bad : f.Blocked) (ok : SelectValid p ts ps f.query out) : False := by
  cases ok with
  | certified _ _ _ child => exact noQuery bad child

private theorem noAggregate (bad : f.Blocked)
    (ok : AggregateContract.Derivation p ts ps f.query out uses) : False := by
  cases ok with
  | plain _ _ _ _ _ _ _ _ _ _ _ _ limit => exact noLimit bad limit

private theorem noArm (bad : f.Blocked) (ok : Arm p ts f.query pending) : False := by
  cases ok with
  | ordinary child =>
    cases child with
    | basic _ _ _ _ _ _ _ _ _ _ _ limit => exact noLimit bad limit
    | recursiveWith ne => exact ne rfl
  | grouped shape =>
    rw [show aggregateInput? f.query = none from rfl] at shape
    contradiction

open WindowContract

/-- Applying named-window binding to a single star and no WINDOW
declarations preserves the complete query, including its LIMIT. -/
private theorem unchanged (same : q = f.query)
    (binding : resolvedQueries q = .ok (child,probes)) : child = f.query := by
  rw [same,show resolvedQueries f.query = .ok (f.query,[]) from rfl] at binding
  cases binding
  rfl

private theorem noWindow (bad : f.Blocked)
    (ok : WindowContract.Valid p ts ps q out) (same : q = f.query) : False := by
  induction ok with
  | plain => cases same
  | named binding _ _ _ _ ih _ => exact ih (unchanged same binding)
  | plainNamed binding inner =>
    rw [unchanged same binding] at inner
    exact noSelect bad inner
  | ordered shape =>
    rw [same,show orderedProjection? f.query = none from rfl] at shape
    contradiction
  | derived shape =>
    rw [same,show windowSource? f.query = none from rfl] at shape
    contradiction
  | ranking shape =>
    rw [same,show rankingProjection? f.query = none from rfl] at shape
    contradiction
  | singleCte shape =>
    rw [same,show singleCte? f.query = none from rfl] at shape
    contradiction
  | grouped shape =>
    rw [same,show groupedParts? f.query = none from rfl] at shape
    contradiction
  | temporal shape =>
    rw [same,show temporalSeries? f.query = none from rfl] at shape
    contradiction

private theorem noNested (bad : f.Blocked)
    (ok : NestedAggregateContract.Derivation p ts ps [] [] f.query out uses) : False := by
  cases ok with
  | select _ _ _ _ _ _ _ _ limit => exact noLimit bad limit

private theorem noProjection (bad : f.Blocked)
    (ok : SetReturningContract.Valid p ts ps [] f.query out uses) : False := by
  cases ok with
  | select _ _ _ _ _ limit => exact noLimit bad limit

private theorem noDescriptor (bad : f.Blocked)
    (ok : Descriptor.Valid p ts ps f.query out) : False := by
  cases ok with
  | select h => exact noSelect bad h
  | aggregate c =>
    obtain ⟨_,proof,_⟩ := c.valid
    exact noAggregate bad proof
  | nestedAggregate c => exact noNested bad c.valid
  | window c => exact noWindow bad c.valid rfl
  | correlated c => cases c.valid
  | projectSet c => exact noProjection bad c.analysis

theorem noChild (bad : f.Blocked) (same : q = f.query) (ok : Child p ts ps q out) : False := by
  subst q
  cases ok with
  | select h => exact noQuery bad h
  | aggregate h => exact noAggregate bad h
  | composed _ h => exact noArm bad h
  | embedded _ h => exact noDescriptor bad h

end LimitCall

structure Exclusion (schema : String) (d : CursorDeclaration) where
  form : LimitCall
  written : d.query = form.query
  plain : d.into = none
  name : nameValid d.name = true
  options : optionsValid d = true
  missing : SuppliedAbsentCall.Refutation schema d.query
  inventory : SuppliedDefinitionCalls.Inventory schema missing.snapshot
  ordinary : SuppliedView.ordinary missing.snapshot.tables = true
  columns : List OutputColumn
  star : ItemsValidCore NoSubqueries .basicV37 [] [] missing.scope [.all none none] columns []
  width : 0 < columns.length ∧ columns.length ≤ 1664
  unbound : form.Blocked

theorem Exclusion.site (c : Exclusion schema d) : c.missing.input = c.form.request := by
  exact Option.some.inj (c.missing.required.symm.trans
    ((congrArg SuppliedAbsentCall.request? c.written).trans c.form.requested))

/-- Neither session state nor the cursor's parameter environment can
supply a signature for this call. The proof is independent of
which diagnostic is reported first in an arbitrary session. -/
theorem Exclusion.noTransition (c : Exclusion schema d) :
    ¬ Transition p c.missing.snapshot.tables ps s (.declare d) after out := by
  intro step
  cases step with
  | declare valid => exact LimitCall.noChild c.unbound c.written valid.child

def exclude? (schema : String) (d : CursorDeclaration) : Option (Exclusion schema d) := do
  match shape : d.query with
  | ⟨.select ⟨[.all none none],some (.table table alias cols ns),none,[],none,false,[]⟩,
      [],false,[],some (.call [fn] [.literal (.int n)]),none,[],false⟩ =>
    let form : LimitCall := ⟨table,alias,cols,ns,fn,n⟩
    if ok : d.into = none ∧ nameValid d.name = true ∧ optionsValid d = true ∧ form.Blocked then
      let miss ← SuppliedAbsentCall.check? schema d.query
      let inventory ← SuppliedDefinitionCalls.inventory? schema miss.snapshot
      let star ← (checkStoredItems 1024 .basicV37 miss.scope [.all none none]).toOption
      if clean : SuppliedView.ordinary miss.snapshot.tables = true ∧ star.uses = [] ∧
          0 < star.output.length ∧ star.output.length ≤ 1664 then
        return ⟨form,shape,ok.1,ok.2.1,ok.2.2.1,miss,inventory.down,clean.1,
          star.output,clean.2.1 ▸ star.valid,clean.2.2,ok.2.2.2⟩
    none
  | _ => none

def conditions := SuppliedAbsentCall.conditions ++ [
  "The supplied ordinary public tables and explicitly empty routine registry are stable. No live cursor session can open this query. The transaction or portal state may determine the first SQLSTATE."]

def Exclusion.json {schema d} (c : Exclusion schema d) : Json :=
  Json.mkObj [("kind",toJson "cursor-transition"),("command",toJson "declare"),
    ("unusedName",toJson d.name),("needsActiveTransaction",toJson (!held d)),
    ("stage",toJson "catalog-check"),("status",toJson "invalid"),("resolution",toJson "closed-routines"),
    ("missingCall",Json.mkObj [("name",toJson c.form.callee),("arity",toJson 1),("range",toJson false)]),
    ("excluded",toJson "cursor.missing_routine"),("obligations",Json.arr #[]),("conditions",toJson conditions)]

end SQLean.SuppliedCursorCall
