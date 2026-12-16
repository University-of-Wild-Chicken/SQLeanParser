import SQLean.RoutineContract.Checker

/-!
A conditional PL/pgSQL call, independent of the caller's explicit schema.
The arguments come from the declaration. For numeric families we check two
different substitutions, including OUT types, using the regular routine proof.
The first-use guard further restricts execution to small scalars, one-dimensional
arrays, finite ranges and nonrecursive straight-line statements or branches.
-/
namespace SQLean.PLpgSQL.Initial.Polymorphic
open Advanced SelectContract RoutineContract

private inductive Kind where
  | element | vector | interval | multi | fixed | boolean | label | metal
  deriving BEq

private def kind (ty : DataType) : Option Kind :=
  match polyType? ty with
  | some ⟨_,.element⟩ | some ⟨_,.nonarray⟩ => some .element
  | some ⟨_,.array⟩ => some .vector
  | some ⟨_,.range⟩ => some .interval
  | some ⟨_,.multirange⟩ => some .multi
  | some ⟨_,.enumType⟩ => some .metal
  | none =>
    match ty with
    | ⟨.int,[]⟩ => some .fixed
    | ⟨.bool,[]⟩ => some .boolean
    | ⟨.text,[]⟩ => some .label
    | _ => none

private abbrev Vars := List (Name × Kind)

private def ref (vars : Vars) : Advanced.Expr → Option Kind
  | .column none n none => vars.lookup n
  | .parameter (.numbered i) => vars.lookup ("$" ++ toString i)
  | _ => none

/-- An element is a small integer in both substitutions. No function call
can change the dimensionality of the array, and the bounds are always finite. -/
private def scalar (vars : Vars) : Advanced.Expr → Bool
  | .binary .add x (.literal (.int i)) => ref vars x == some .element && i ≤ 100
  | .subscript x [.index (.literal (.int 1))] => ref vars x == some .vector
  | .call [f] [x] => (f == "lower" || f == "upper") && ref vars x == some .interval
  | x => ref vars x == some .element

private def expression (vars : Vars) (e : Advanced.Expr) : Option Kind := do
  if scalar vars e then return .element
  match e with
  | .literal (.bool _) => return .boolean
  | .isNull x _ => guard (ref vars x).isSome; return .boolean
  | .binary .lt (.call ["array_upper"] [x,.literal (.int 1)]) size =>
    guard (ref vars x == some .vector && ref vars size == some .fixed)
    return .boolean
  | .array xs =>
    guard (!xs.isEmpty && xs.length ≤ 32 && xs.all (scalar vars))
    return .vector
  | .concat (.cast x ⟨.text,[]⟩) (.literal (.text suffix)) =>
    guard (ref vars x == some .metal && suffix.utf8ByteSize ≤ 1024)
    return .label
  | .concat x y =>
    guard ((ref vars x == some .vector && scalar vars y) ||
      (ref vars y == some .vector && scalar vars x))
    return .vector
  | .call ["array_fill"] [x,.array [.literal (.int n)]] =>
    guard (scalar vars x && n > 0 && n ≤ 32)
    return .vector
  | .call ["multirange"] [x] =>
    guard (ref vars x == some .interval)
    return .multi
  | x => ref vars x

private def program (result : Option Kind) : Nat → Vars → PLProgram → Bool
  | 0, _, _ => false
  | _+1, _, .done => true
  | _+1, _, .returnVoid .done => result.isNone
  | _+1, vars, .returnValue value .done => result.isSome && expression vars value == result
  | fuel+1, vars, .declared [.typeRef n [arg] false false none none] body .done =>
    match vars.lookup arg with
    | some k => (vars.lookup n).isNone && !n.startsWith "$" && program result fuel ((n,k)::vars) body
    | none => false
  | fuel+1, vars, .assign n e tail =>
    (vars.lookup n).isSome && expression vars e == vars.lookup n && program result fuel vars tail
  | fuel+1, vars, .raiseMessage .notice _ [x] tail =>
    (ref vars x).isSome && program result fuel vars tail
  | fuel+1, vars, .branch cond yes no tail =>
    expression vars cond == some .boolean && program result fuel vars yes &&
      program result fuel vars no && program result fuel vars tail
  | _, _, _ => false

private def inputs (r : Routine) : Option (List Kind) := do
  let .plpgsql b := r.body | none
  guard (hasPolySignature r && r.arguments.all fun a => a.mode == .input || a.mode == .output)
  let result ← match r.result with
    | .scalar t => some <$> kind t
    | .inferredOutput => some none
    | _ => none
  let mut vars := []
  for (a,i) in r.arguments.zipIdx do
    let k ← kind a.type
    vars := ("$" ++ toString (i+1),k) :: vars
    if let some n := a.name then
      guard (!n.startsWith "$" && n != "found")
      vars := (n,k) :: vars
  guard (program result 16 vars b)
  (inputArgs r).mapM fun a => kind a.type

private def metal : Caller :=
  {enumInvocation := some (
    {searchPath := ["pg_catalog","public"], enums := [⟨⟨"public","probe_metal"⟩,["silver","gold"]⟩], relations := []},
    ⟨.named (some "public") "probe_metal",[]⟩)}

private def numericInput (decimal : Bool) : Kind → Option (ScalarType × String)
  | .fixed => some (.int32,"4::integer")
  | .element => some (if decimal then (.numeric [],"7::numeric") else (.int64,"7::bigint"))
  | .vector => some (if decimal then (.array (.numeric []),"ARRAY[5,11]::numeric[]") else (.array .int64,"ARRAY[5,11]::bigint[]"))
  | .interval => some (if decimal then (.catalogAtom .numrange,"numrange(2,8)") else (.catalogAtom .int8range,"int8range(2,8)"))
  | _ => none

private def numericCall (ks : List Kind) (decimal : Bool) : Option (Caller × String) := do
  let actuals ← ks.mapM (numericInput decimal)
  return ({routineInvocationTypes := some (actuals.map Prod.fst)},
    "(" ++ String.intercalate ", " (actuals.map Prod.snd) ++ ")")

/-- Retain the caller with the derivation for the original routine, before
its polymorphic signature has been specialized. -/
structure Call (r : Routine) where
  caller : Caller
  actuals : String
  valid : RoutineContract.Certificate .basicV37 [] r caller

private def confirm (r : Routine) (v : Caller × String) : Option (Call r) := do
  let cert ← (RoutineContract.check .basicV37 [] r 1024 v.1).toOption
  return ⟨v.1,v.2,cert.down⟩

def certify (r : Routine) : Option (Call r × Option (Call r)) := do
  let ks ← inputs r
  if ks == [.metal] then
    return (← confirm r (metal,"('gold'::public.probe_metal)"), none)
  let wide ← confirm r (← numericCall ks false)
  let decimal ← confirm r (← numericCall ks true)
  return (wide,some decimal)

/-- Each vector denotes a separate first use on a fresh registration. -/
def condition? (r : Routine) : Option String := do
  let (first,other) ← certify r
  if let some second := other then
    return "The two independent calls use " ++ first.actuals ++ " and " ++ second.actuals ++ "."
  return "A fresh public.probe_metal enum has labels silver and gold. The call uses " ++ first.actuals ++ "."

end SQLean.PLpgSQL.Initial.Polymorphic
