import SQLean.AggregateAnalysis
import SQLean.AggregateContract.Resolution
import SQLean.InitialCatalog.QueryObligations

/-! Closed stock aggregate analysis for the fresh and explicit empty catalog
profiles. These checks derive result descriptors or analysis failures without
executing any aggregate, input expression or set-returning function. -/
namespace SQLean.InitialCatalog.GroupedInputs
open Advanced SelectContract

def conditions : List String := QueryObligations.conditions ++ [
  "The server uses C locale settings and the default DateStyle. The visible catalog has no user-defined types, casts, operators or callable overloads."]

/-- Invert the checked pg_type inventory for the wire descriptor. Type
modifiers and array dimensions do not alter a PostgreSQL base type OID. -/
def oid? (t : ScalarType) : Option Nat :=
  [16,17,18,19,20,21,23,25,26,27,28,114,142,600,601,602,603,604,628,700,701,718,869,
   1005,1007,1009,1016,1021,1022,1028,1042,1043,1082,1083,1114,1184,1186,1266,1560,1562,
   1700,2205,2206,2249,2278,2950,3220,3614,3615,3734,3769,3802,3904,3906,3908,3910,3912,
   3926,4072,5069].find? (fun n => decide (FunctionInventory.scalar n = some t.unmodified))

theorem oid?_sound {t n} (found : oid? t = some n) :
    FunctionInventory.scalar n = some t.unmodified :=
  of_decide_eq_true (List.find?_some (p := fun n =>
    decide (FunctionInventory.scalar n = some t.unmodified)) found)

/-- Refuse the entire descriptor if even one field lacks an OID. -/
def descriptor? : List OutputColumn → Option (List (String × Nat))
  | [] => some []
  | c :: cs => do
    let n ← oid? c.type.base
    return (c.name,n) :: (← descriptor? cs)

theorem descriptor?_sound {cols fields} (found : descriptor? cols = some fields) :
    fields.map (fun f => (f.1, FunctionInventory.scalar f.2)) =
      cols.map (fun c => (c.name, some c.type.base.unmodified)) := by
  induction cols generalizing fields with
  | nil =>
    simp [descriptor?] at found
    simp [← found]
  | cons c cs ih =>
    cases ho : oid? c.type.base with
    | none => simp [descriptor?, ho] at found
    | some n =>
      cases ht : descriptor? cs with
      | none => simp [descriptor?, ho, ht] at found
      | some tail =>
        simp [descriptor?, ho, ht] at found
        subst fields
        simp [oid?_sound ho, ih ht]

/-- The unary SUM and AVG catalog rows share the numeric and interval
inputs. Only SUM additionally accepts money. Use the registered signatures
for both result selection and elimination of inapplicable rows. -/
private def overloads (fn : AggregateFn) : List FunctionOverload :=
  [ScalarType.smallInt,.int32,.int64,.numeric [],.real,.doublePrecision,
    .interval [],.catalogAtom .money].filterMap fun t =>
    (aggregateSignature fn t).map fun out => ⟨[t],out⟩

/-- Failure to select a unique overload is ambiguous only if there are
competing viable candidates. For untyped NULL, numeric and interval inputs
both survive and no string category is available to break the tie. -/
private def Ambiguous (fn : AggregateFn) : Prop :=
  let rows := overloads fn
  (rows.any (fun f => f.inputs == [.int32])) = true ∧
    (rows.any (fun f => f.inputs == [.interval []])) = true ∧
    resolveOverload rows [.unknown true] = none

private theorem ambiguous_null {fn : AggregateFn} (eligible : fn = .avg ∨ fn = .sum) :
    Ambiguous fn := by
  rcases eligible with rfl | rfl <;> unfold Ambiguous <;> decide

private structure NullFault (q : Advanced.Query) where
  fn : AggregateFn
  distinct : Bool
  label : Option Name
  shape : q = { body := .select { items := [.expression (.aggregate fn .null distinct) label] } }
  competing : Ambiguous fn
  resolution : AggregateContract.Resolution.Witness true .basicV37 [] q
  fault : resolution.fault = .unknownInput

private def nullFault? (q : Advanced.Query) : Option (NullFault q) := do
  match shape : q with
  | ⟨.select ⟨[.expression (.aggregate fn .null d) label],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ =>
    guard (label.all TableNamespace.idOK)
    if eligible : fn = .avg ∨ fn = .sum then
      let w ← AggregateContract.Resolution.refute? true .basicV37 [] 1024 q
      if h : w.fault = .unknownInput then
        return ⟨fn,d,label,shape,ambiguous_null eligible,w,h⟩
    none
  | _ => none

/-- Resolve the FROM scope and all targets before grouping. The grouped
judgment retains the first target error even when a later nested aggregate
or grouping ordinal is invalid. Unknown extrema instead bind as text. -/
def evaluate (q : Advanced.Query) : Option (Except String (List (String × Nat))) := do
  if let some decision := AggregateAnalysis.statement? (.query q) then
    match decision.val with
    | .rejected state => return .error state
    | .projected cols => return .ok (← descriptor? cols)
  if let some (.extrema w) := QueryObligations.check? q then
    return .ok (← descriptor? w.checked.output)
  let _ ← nullFault? q
  return .error "42725"

end SQLean.InitialCatalog.GroupedInputs
