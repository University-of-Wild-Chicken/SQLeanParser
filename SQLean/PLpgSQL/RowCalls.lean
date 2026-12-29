import SQLean.PLpgSQL.RowCoercion
import SQLean.PLpgSQL.StreamTransfer
import SQLean.PLpgSQL.RuntimeSQL

/-! Concrete invocations of routines with named row results. The typed
declaration fixes the result identity and the computation. Table scan order,
nextval observations and results of other functions are external inputs.
Row values are in live attribute order, as they are in a FROM invocation. -/
namespace SQLean.PLpgSQL.RowCalls
open Advanced SelectContract BodyTransfer RowEntry
open Lean (Json toJson)

def operation : Use r → String
  | .pair .. => "row-construction"
  | .mismatch .. => "scalar-mismatch"
  | .scan .. => "table-scan"
  | .conflict .. => "variable-conflict"
  | .stream p => match p.plan with
    | .firstRow .. => "select-into"
    | .sequence .. => "sequence"
    | .mapped .. => "series-map"
    | .slices .. => "array-slice"

def pending (p : RowEntry.Plan r) : Json :=
  Json.mkObj [("kind","row-result"),("stage","function-invocation"),("invocation","unresolved"),
    ("type",toJson p.header.target),("returnsSet",toJson p.header.many),
    ("operation",toJson (operation p.use)),
    ("obligations",toJson ["registered-declaration","visible-row-descriptor","evaluated-inputs","external-sources"]),
    ("conditions",toJson ["The declared result must resolve to one row descriptor. The program can also require a scan in execution order, sequence values or results from other calls."])]

def layout? : List OutputColumn → Option Descriptor
  | [x,y] => do
    guard (x.type.base == .int32 || x.type.base == .int64)
    let label ← match y.type.base with
      | .text => pure Label.text
      | .varchar [] => pure Label.varchar
      | .varchar [w] => do guard (0 < w && w ≤ 10485760); pure (Label.limited w)
      | _ => none
    return ⟨x.type.base == .int64,label⟩
  | _ => none

abbrev Values := List (List Json)
abbrev Outcome := Except String Values

def pairRows (rows : PairRows) : Values := rows.map fun
  | none => [.null,.null]
  | some row => [toJson row.number,toJson row.label]

def bigRows (rows : List BigRow) : Values :=
  rows.map fun (x,y) => [toJson x,toJson y]

private def number? (wide : Bool) (v : Json) : Option (Option Int) := do
  if v == .null then return none
  let i ← v.getInt?.toOption
  let limit : Int := if wide then 9223372036854775808 else 2147483648
  guard (toJson i == v && -limit ≤ i && i < limit)
  return some i

/-- The unqualified names are resolved before any rows are read. -/
theorem emptyConflict (p : Conflict) (mode : p.mode = .error) :
    p.resolve [] = .error "42702" := by simp [Conflict.resolve,mode]

private def conflict? (p : Conflict) (cols : List OutputColumn) (src : Json) : Option Outcome := do
  guard (ScanTransfer.ordinary p.relation p.first && ScanTransfer.ordinary p.relation p.second)
  let [rows] ← ScanTransfer.scans? cols src | none
  return ScanTransfer.evaluate p cols rows

def first (width : Nat) (matches_ : Values) : Values :=
  [matches_.head?.getD (List.replicate width Json.null)]

theorem firstHit (width : Nat) (hit : List Json) (tail : Values) :
    first width (hit::tail) = [hit] := rfl

theorem noHit (width : Nat) :
    first width [] = [List.replicate width Json.null] := rfl

def selectInto (cols : List OutputColumn) (col : Name) (value : Option Int) (rows : Values) :
    Option Outcome := do
  let some (field,idx) := ScanTransfer.find? cols col | return .error "42703"
  if ScanTransfer.noEquality field.type.base then return .error "42883"
  guard (ScanTransfer.integerKey field.type.base)
  return .ok (first cols.length (ScanTransfer.matching idx value rows))

private def selectInto? (table col : Name) (cols : List OutputColumn) (source : Json)
    (args : List Json) : Option Outcome := do
  let [key] := args | none
  let value ← number? false key
  guard (ScanTransfer.ordinary table col)
  let [rows] ← ScanTransfer.scans? cols source | none
  selectInto cols col value rows

private def series? (lo hi : Int) : Option (List Int) := do
  let n := (hi - lo + 1).toNat
  guard (n ≤ 4096)
  return (List.range n).map fun i => lo + Int.ofNat i

abbrev Execution := Outcome × Option RowSequence.Trace

private def sequence? (seq : Name) (cols : List OutputColumn) (source : Option Json)
    (args : List Json) : Option Execution := do
  let fits := StreamTransfer.acceptsNext cols
  let [l,h] := args | none
  let lo ← number? false l
  let hi ← number? false h
  let nullBound := lo.isNone || hi.isNone
  let indices ← if nullBound then pure [] else series? (← lo) (← hi)
  let some src := source
    | if nullBound then return (.error "22004",none)
      else if indices.isEmpty then return (.ok [],none)
      else none
  if let some code := StreamTransfer.lookup? seq src then
    guard (RuntimeSQL.simpleIdentifier seq)
    return (StreamTransfer.beforeNext nullBound indices code,none)
  if let some params := RowSequence.inputs? seq src then
    guard (RuntimeSQL.simpleIdentifier seq)
    let (outcome,trace) := StreamTransfer.run fits indices params
    return (if nullBound then .error "22004" else outcome,some trace)
  let raw ← (src.getObjValAs? (List Json) "nextval").toOption
  guard (src == Json.mkObj [("sequence",toJson seq),("nextval",toJson raw)])
  let values ← raw.mapM fun v => do
    let some i ← number? true v | none
    return i
  guard (StreamTransfer.attempts fits indices == values.length)
  return (if nullBound then .error "22004" else StreamTransfer.deliver fits indices values,none)

private def mapped? (fn : Name) (start divisor : Nat) (cols : List OutputColumn)
    (src : Json) (args : List Json) : Option Outcome := do
  let [n] := args | none
  let lim ← number? false n
  let rows ← match lim with
    | none => pure []
    | some high => series? (-Int.ofNat start) high
  let indices := rows.filter fun i => i % Int.ofNat divisor == 0
  if (src.getObjVal? "candidates").isOk then
    guard (RuntimeSQL.simpleIdentifier fn)
    StreamTransfer.map? fn src cols indices
  else
    -- Existing observations fix a (text) → text binding.
    guard (cols.map (·.type.base) == [.text,.int32,.bool])
    let calls ← (src.getObjValAs? StreamTransfer.Observations "calls").toOption
    guard (src == Json.mkObj [("function",toJson fn),("calls",toJson calls)])
    StreamTransfer.project [⟨.text,.text⟩] cols indices calls

def execute? (p : RowEntry.Plan r) (cols : List OutputColumn)
    (table : Bool) (doc : Json) : Option Execution := do
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationArguments","routineInvocationNulls",
      "plpgsqlRowSource"].contains k)
  let vs := (obj.get? "routineInvocationArguments").getD (.arr #[])
  let args := (← vs.getArr?.toOption).toList
  guard (args.length == r.arguments.length)
  if let some nulls := obj.get? "routineInvocationNulls" then
    guard (nulls == toJson (args.map (· == .null)))
  let src := obj.get? "plpgsqlRowSource"
  -- All nonempty inputs in these plans are int4, including skipped calls.
  guard (args.all (fun v => (number? false v).isSome))
  if p.header.behavior.strict && args.contains .null then
    guard src.isNone
    return (.ok (if p.header.many then [] else first cols.length []),none)
  match p.use with
  | .pair proof _ =>
    guard (src.isNone && proof.target == p.header.target)
    if let some layout := layout? cols then
      return ((layout.run (conversion r) proof.plan).map pairRows,none)
    return (← RowCoercion.run? r cols proof.plan,none)
  | .mismatch .. =>
    guard src.isNone
    return (.error "42804",none)
  | .scan proof =>
    guard (table && proof.plan.relation == p.header.target)
    let scans ← ScanTransfer.scans? cols (← src)
    guard (scans.length == if proof.plan.twice then 2 else 1)
    return (.ok scans.flatten,none)
  | .conflict proof =>
    guard (table && proof.plan.relation == p.header.target)
    return (← conflict? proof.plan cols (← src),none)
  | .stream proof =>
    match proof.plan with
    | .firstRow name col =>
      guard (table && name == p.header.target)
      return (← selectInto? name col cols (← src) args,none)
    | .sequence t seq =>
      guard (t == p.header.target)
      sequence? seq cols src args
    | .mapped t fn start divisor =>
      guard (t == p.header.target)
      return (← mapped? fn start divisor cols (← src) args,none)
    | .slices _ => none

def runs? (p : RowEntry.Plan r) (cols : List OutputColumn)
    (table : Bool) (doc : Json) : Option Outcome :=
  (execute? p cols table doc).map Prod.fst

structure Call (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) where
  columns : List OutputColumn
  bound : tableRow? (catalog ++ types) none p.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r catalog {compositeTypes := types} = some ctx ∧
    ctx.rowResult = some (.named columns) ∧ ctx.rowSet = p.header.many
  outcome : Outcome
  effect : Option RowSequence.Trace
  executed : execute? p columns (tableRow? catalog none p.header.target).isSome doc = some (outcome,effect)

theorem Call.evaluated {p : RowEntry.Plan r} (c : Call p catalog types doc) :
    runs? p c.columns (tableRow? catalog none p.header.target).isSome doc = some c.outcome := by
  rw [runs?,c.executed]
  rfl

def check? (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) :
    Option (Call p catalog types doc) :=
  match h : tableRow? (catalog ++ types) none p.header.target with
  | none => none
  | some cols =>
    match e : execute? p cols (tableRow? catalog none p.header.target).isSome doc with
    | none => none
    | some result =>
      some ⟨cols,h,p.header.instantiate catalog {compositeTypes := types} cols h,result.1,result.2,e⟩

theorem Call.unique {p : RowEntry.Plan r} (a b : Call p catalog types doc) :
    a.outcome = b.outcome := by
  have same := Option.some.inj (a.bound.symm.trans b.bound)
  have h := a.evaluated
  rw [same,b.evaluated] at h
  exact (Option.some.inj h).symm

theorem Call.effect_unique {p : RowEntry.Plan r} (a b : Call p catalog types doc) :
    a.effect = b.effect := by
  have same := Option.some.inj (a.bound.symm.trans b.bound)
  have h := a.executed
  rw [same,b.executed] at h
  exact congrArg Prod.snd (Option.some.inj h).symm

def Call.report {p : RowEntry.Plan r} (c : Call p catalog types doc) : Json :=
  let fields := match c.outcome with
    | .ok rows => [("sqlstate",toJson "00000"),("rows",toJson rows)]
    | .error code => [("sqlstate",toJson code)]
  Json.mkObj ([("type",toJson p.header.target),("operation",toJson (operation p.use)),
    ("columns",toJson (c.columns.map (·.name)))] ++ fields ++
    (c.effect.map fun t => [("sequenceEffect",t.report)]).getD [])

def conditions : List String := [
  "The declaration is installed and the named result resolves to the supplied row with exactly the stated live fields. Standard PL/pgSQL settings, operators, casts and UTF8 apply.",
  "Where supplied, the sequence lookup closes the name to absence or to a readable ordinary table. Mapper candidates exhaust the visible unary scalar functions, with no defaults, variadics, set results, special syntax or type-name conversion. Legacy mapped calls assume a text-to-text binding. Standard generate_series order and stock overload resolution apply.",
  "Rows are in FROM projection order. Scans give visible rows in execution order. Supplied observations are successful and complete. Sequence parameters instead describe the visible, permitted stock nextval target with CACHE 1, no outstanding cached values or competing activity. No other errors or hooks intervene."]

end SQLean.PLpgSQL.RowCalls
