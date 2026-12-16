import SQLean.RoutineContract.Spec

/-! SQL-language result assignment for a single literal. This judgment has
no namespace lookups. The caller must use stock implicit and assignment
casts. Procedures use their OUT descriptor, not a scalar return type. -/
namespace SQLean.RoutineContract.LiteralResult
open Advanced SelectContract

def column? : Advanced.Expr → Option ScalarType
  | .null | .literal (.text _) => some .text
  | .literal (.bool _) => some .bool
  | .literal (.int n) => if n ≤ 2147483647 then some .int32 else none
  | _ => none

private def value? : RoutineBody → Option Advanced.Expr
  | .quoted [.query ⟨.select ⟨[.expression x none],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩]
  | .atomic [.query ⟨.select ⟨[.expression x none],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩] none
  | .directReturn x => some x
  | _ => none

inductive Target where
  | scalar (type : ScalarType)
  | output (type : ScalarType)
  deriving Repr

def Target.base : Target → ScalarType
  | .scalar t | .output t => t

def Target.kind : Target → String
  | .scalar _ => "scalar-result"
  | .output _ => "procedure-output"

private def target? (r : Routine) : Option Target := do
  match r.arguments,r.result with
  | [],.scalar t => return .scalar (← routineType t)
  | [arg],.procedure =>
    guard (arg.mode == .output && arg.name.isSome && (r.body matches .quoted _))
    return .output (← routineType arg.type)
  | _,_ => none

/-- SELECT and direct RETURN first project bare strings and NULL as TEXT.
The integer / boolean casts are explicit-only. Neither scalar destination
admits assignment conversion from an already projected TEXT column. -/
def incompatible : ScalarType → ScalarType → Bool
  | .text,.int32 | .text,.bool | .int32,.bool | .bool,.int32 => true
  | _,_ => false

structure Rejection (r : Routine) where
  header : headerSupported r = true
  simple : r.properties.isEmpty = true ∧ r.defaults.isEmpty = true ∧ r.schema.all (· == "public") = true
  target : Target
  selected : target? r = some target
  expr : Advanced.Expr
  result : value? r.body = some expr
  projected : ScalarType
  typed : column? expr = some projected
  mismatch : incompatible projected target.base = true
  refused : sqlResultAssignable projected target.base = false

theorem Rejection.notAssignable (p : Rejection r) :
    ¬ sqlResultAssignable p.projected p.target.base = true := by
  simp [p.refused]

def refute? (r : Routine) : Option (Rejection r) := do
  if ok : headerSupported r = true ∧ r.properties.isEmpty = true ∧
      r.defaults.isEmpty = true ∧ r.schema.all (· == "public") = true then
    match ht : target? r with
    | none => none
    | some target =>
      match hv : value? r.body with
      | none => none
      | some x =>
        match hc : column? x with
        | none => none
        | some t =>
          if bad : incompatible t target.base = true ∧ sqlResultAssignable t target.base = false then
            return ⟨ok.1,ok.2,target,ht,x,hv,t,hc,bad.1,bad.2⟩
          else none
  else none

end SQLean.RoutineContract.LiteralResult
