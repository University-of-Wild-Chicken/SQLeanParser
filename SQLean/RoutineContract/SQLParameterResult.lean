import SQLean.RoutineContract.FinalProjection

/-! Refute an incompatible scalar or explicit RECORD result of a
parameterized SQL routine. Ordinary expression typing must succeed first.
Restrict each projected expression to scalars so a composite expression
cannot account for multiple declared output slots. -/
namespace SQLean.RoutineContract.SQLParameterResult
open Advanced SelectContract

private def scalar : Advanced.Expr → Bool
  | .parameter (.numbered n) => n > 0
  | .binary .add x y => scalar x && scalar y
  | x => (LiteralResult.column? x).isSome

private def statement? : RoutineBody → Option Advanced.WithBody
  | .quoted [.query q] => do
    let ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
    guard (!items.isEmpty && items.length ≤ 1664 && items.all fun
      | .expression x none => scalar x
      | _ => false)
    return .query q
  | _ => none

private def ordinary (t : DataType) := t.modifiers.isEmpty && (routineType t matches some .int32 | some .bool | some .text)

private def destinations? (r : Routine) : Option (List OutputColumn) := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && r.schema.all (· == "public") &&
    !(inputArgs r).isEmpty && r.arguments.length ≤ 100 &&
    r.arguments.all (fun a => (a.mode == .input || a.mode == .output) && ordinary a.type))
  let .scalar ty := r.result | none
  if (outputArgs r).isEmpty then
    guard (ordinary ty)
    let t ← routineType ty
    return [⟨r.name,⟨t,true⟩,t.defaultCollation⟩]
  guard ((outputArgs r).length ≥ 2)
  let ⟨.named ns "record",[]⟩ := ty | none
  guard (ns.all (· == "pg_catalog"))
  outputColumns? r

structure Rejection (r : Routine) where
  header : headerSupported r = true
  targets : List OutputColumn
  declared : destinations? r = some targets
  query : Advanced.WithBody
  projected : statement? r.body = some query
  last : Option (List OutputColumn)
  typed : QueriesValid .basicV37 [] r [query] last
  issue : FinalProjection.FailureKind
  selected : FinalProjection.classify targets last = some issue
  incompatible : bodyOutputFits r last = false

def refute? (r : Routine) : Option (Rejection r) := do
  if header : headerSupported r then
    match declared : destinations? r, projected : statement? r.body with
    | some targets, some q =>
      let checked ← (checkQueries 1024 .basicV37 [] r [q]).toOption
      if bad : bodyOutputFits r checked.val = false then
        match issue : FinalProjection.classify targets checked.val with
        | some why => return ⟨header,targets,declared,q,projected,_,checked.property,why,issue,bad⟩
        | none => none
      else none
    | _, _ => none
  else none

end SQLean.RoutineContract.SQLParameterResult
