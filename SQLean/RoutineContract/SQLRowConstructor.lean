import SQLean.RoutineContract.CompositeArguments

/-! A single ROW expression in a quoted SQL function is offered to
the declared composite as a whole. Its live fields are then consumed
in order, using assignment coercion for a bare ROW and explicit coercion
for ROW(...)::result_type. Both width and field errors are 42846. -/
namespace SQLean.RoutineContract.SQLRowConstructor
open Advanced SelectContract
open Lean (Json toJson)

inductive Mode where
  | assignment | explicit
  deriving BEq, DecidableEq, Repr

def supported : ScalarType → Bool
  | .smallInt | .int32 | .int64 | .numeric [] | .real | .doublePrecision
  | .bool | .text | .date => true
  | _ => false

/-- Stock assignment paths plus conversions available only to an
explicit cast. Text input is converted by I/O at execution. -/
def converts (mode : Mode) (src dst : ScalarType) : Bool :=
  src == dst || dst == .text || (src.numericRank.isSome && dst.numericRank.isSome) ||
    (mode == .explicit && (src == .text ||
      (src == .int32 && dst == .bool) || (src == .bool && dst == .int32)))

inductive Fits (mode : Mode) : List ScalarType → List ScalarType → Prop where
  | nil : Fits mode [] []
  | cons (cast : converts mode a b = true) (rest : Fits mode xs ys) :
      Fits mode (a :: xs) (b :: ys)

inductive Problem where
  | tooFew | tooMany | field
  deriving DecidableEq, BEq, Repr

def Problem.message : Problem → String
  | .tooFew => "The input row has too few columns"
  | .tooMany => "The input row has too many columns"
  | .field => "No stock coercion for the indicated row field"

def failure (mode : Mode) (i : Nat) : List ScalarType → List ScalarType → Option (Nat × Problem)
  | [], [] => none
  | [], _ :: _ => some (i,.tooFew)
  | _ :: _, [] => some (i,.tooMany)
  | a :: xs, b :: ys =>
    if converts mode a b then failure mode (i+1) xs ys else some (i,.field)

/-- A length mismatch does not mask an earlier failed conversion.
The position increases only across a pair with a usable cast. -/
inductive FirstFailure (mode : Mode) :
    Nat → List ScalarType → List ScalarType → Nat → Problem → Prop where
  | missing : FirstFailure mode i [] (b :: ys) i .tooFew
  | excess : FirstFailure mode i (a :: xs) [] i .tooMany
  | incompatible (bad : converts mode a b = false) :
      FirstFailure mode i (a :: xs) (b :: ys) i .field
  | later (ok : converts mode a b = true) (rest : FirstFailure mode (i+1) xs ys j issue) :
      FirstFailure mode i (a :: xs) (b :: ys) j issue

theorem failure_some_iff {mode i xs ys j issue} :
    failure mode i xs ys = some (j,issue) ↔ FirstFailure mode i xs ys j issue := by
  constructor
  · induction xs generalizing i ys with
    | nil =>
      cases ys with
      | nil => rintro ⟨⟩
      | cons b ys =>
        simp only [failure,Option.some.injEq,Prod.mk.injEq]
        rintro ⟨rfl,rfl⟩
        exact .missing
    | cons a xs ih =>
      cases ys with
      | nil =>
        simp only [failure,Option.some.injEq,Prod.mk.injEq]
        rintro ⟨rfl,rfl⟩
        exact .excess
      | cons b ys =>
        cases eq : converts mode a b with
        | true =>
          simp only [failure,eq,ite_true]
          exact fun h => .later eq (ih h)
        | false =>
          simp [failure,eq]
          rintro rfl rfl
          exact .incompatible eq
  · intro h
    induction h with
    | missing | excess => rfl
    | incompatible bad => simp [failure,bad]
    | later ok _ ih => simp [failure,ok,ih]

theorem failure_none_iff {mode i xs ys} : failure mode i xs ys = none ↔ Fits mode xs ys := by
  induction xs generalizing ys i with
  | nil =>
    cases ys <;> constructor
    · exact fun _ => .nil
    · exact fun _ => rfl
    · rintro ⟨⟩
    · rintro ⟨⟩
  | cons a xs ih =>
    cases ys with
    | nil =>
      constructor <;> intro h <;> cases h
    | cons b ys =>
      constructor
      · intro h
        simp only [failure] at h
        split at h
        · exact .cons (by assumption) (ih.mp h)
        · contradiction
      · intro h
        cases h with
        | cons cast rest => simp [failure,cast,ih.mpr rest]

theorem Fits.width {mode xs ys} (h : Fits mode xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

structure Plan where
  mode : Mode
  elements : List Advanced.Expr

private def plan? (r : Routine) : Option Plan := do
  let .quoted [.query ⟨.select ⟨[.expression e _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] := r.body | none
  let ty ← match r.result with
    | .scalar t | .setOf t => some t
    | _ => none
  match e with
  | .row xs => return ⟨.assignment,xs⟩
  | .cast (.row xs) target =>
    guard (target == ty)
    return ⟨.explicit,xs⟩
  | _ => none

private def input? (arg : RoutineArgument) : Option ScalarType := do
  guard (arg.mode == .input && arg.type.modifiers.isEmpty)
  let t ← routineType arg.type
  guard (supported t)
  return t

/-- The SELECT has no FROM item. Unqualified parameter names therefore
cannot be claimed by a closer relation. No unknown-type literals enter. -/
private def element? (r : Routine) : Advanced.Expr → Option ScalarType
  | .parameter (.numbered n) => do
    guard (n > 0)
    input? (← r.arguments[n-1]?)
  | .column none name none => do
    let [a] := r.arguments.filter (·.name == some name) | none
    input? a
  | .literal (.int n) => if n ≤ 2147483647 then some .int32 else none
  | .literal (.bool _) => some .bool
  | _ => none

def compact (schema : String) : Bool := Id.run do
  let .ok obj := Json.parse schema >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) && obj.toList.all fun (k,v) =>
    k == "tables" || k == "plpgsqlCompositeTypes" || (k == "rawModeVariables" && v == Json.arr #[])

private def ordinary (r : Routine) : Bool :=
  r.schema.all (· == "public") && r.defaults.isEmpty && !r.replace &&
  r.arguments.all (fun a => (input? a).isSome) &&
  r.properties.all (fun | .volatility _ => true | _ => false) && bodyAccessSupported r

structure Certificate (catalog : Catalog) (r : Routine) where
  environment : EnvironmentEvidence .basicV37 catalog []
  header : headerSupportedAt catalog {} r = true
  ordinaryInputs : ordinary r = true
  plan : Plan
  shape : plan? r = some plan
  width : plan.elements.length ≤ 1600
  row : CompositeArguments.Row
  result : CompositeArguments.resultRow? false catalog r.result = some row
  named : namedSqlRow? catalog {} r = some row.columns
  targets : row.columns.all (fun c => supported c.type.base &&
    c.collation == c.type.base.defaultCollation) = true
  sources : List ScalarType
  bound : plan.elements.mapM (element? r) = some sources

variable {catalog : Catalog} {r : Routine}

def Certificate.issue (c : Certificate catalog r) :=
  failure c.plan.mode 1 c.sources (c.row.columns.map (·.type.base))

theorem Certificate.refutes (c : Certificate catalog r) {i p} (bad : c.issue = some (i,p)) :
    ¬ Fits c.plan.mode c.sources (c.row.columns.map (·.type.base)) := by
  intro good
  have h : c.issue = none := failure_none_iff.mpr good
  rw [bad] at h
  contradiction

def check? (catalog : Catalog) (r : Routine) : Option (Certificate catalog r) := do
  if ordinaryInputs : ordinary r then
    match shape : plan? r, result : CompositeArguments.resultRow? false catalog r.result with
    | some plan, some row =>
      if width : plan.elements.length ≤ 1600 then
        if named : namedSqlRow? catalog {} r = some row.columns then
          if targets : row.columns.all (fun c => supported c.type.base &&
              c.collation == c.type.base.defaultCollation) then
            if header : headerSupportedAt catalog {} r then
              match bound : plan.elements.mapM (element? r) with
              | some sources =>
                let env ← (checkEnvironment .basicV37 catalog []).toOption
                return ⟨env.down,header,ordinaryInputs,plan,shape,width,row,result,named,targets,sources,bound⟩
              | none => none
      none
    | _,_ => none
  else none

def Certificate.report (c : Certificate catalog r) (render : ScalarType → String) : Json :=
  Json.mkObj [("schema",toJson c.row.identity.schema),("name",toJson c.row.identity.name),
    ("coercion",toJson (if c.plan.mode == .explicit then "explicit" else "assignment")),
    ("inputs",toJson (c.sources.map render)),("fields",toJson (c.row.columns.map OutputColumn.name)),
    ("destinations",toJson (c.row.columns.map fun f => render f.type.base)),
    ("failurePosition",toJson (c.issue.map Prod.fst))]

def conditions := CompositeArguments.conditions ++ [
  "The effective casts between every pair of source and target field types match stock PostgreSQL 16.15, with no extra user-defined conversions. Built-in type names are unshadowed.",
  "The named result is an ordinary table row or standalone composite. Fields are supplied in live attribute order. Value conversion and table constraints are outside body validation."]

end SQLean.RoutineContract.SQLRowConstructor
