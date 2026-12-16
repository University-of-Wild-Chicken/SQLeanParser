import SQLean.InitialCatalog.MaterializationRegistration

/-!
A symbolic CTAS destination for int4 series independent of the bounded
materialized-row state. A zero-based index names a generated row occurrence,
not a heap location or a promised query order. The row is a list of scalar
terms: repeated text remains compressed and volatile values retain their
individual call sites. Describing a population never evaluates a call.
-/
namespace SQLean.InitialCatalog.SeriesPopulation
open Advanced SelectContract MaterializationRegistration

def profileName := "sqlean-pg16-initial-series-population-v0.1"

def conditions :=
  ["Stock PostgreSQL 16.15 generator, repeat, random and UTF8 int4 output, bootstrap heap defaults and privileges. The symbolic population describes completed CTAS assuming sufficient resources and no interruption. Volatile results, heap order, storage size and a reusable materialization snapshot are outside the contract."]

structure Series where
  first : Int
  stop : Int
  step : Int
  deriving Lean.ToJson

def Series.value (s : Series) (i : Nat) := s.first + i * s.step

def Series.distance (s : Series) := if 0 < s.step then s.stop - s.first else s.first - s.stop

def Series.cardinality (s : Series) :=
  if s.distance < 0 ∨ s.step = 0 then 0 else s.distance.toNat / s.step.natAbs + 1

/-- Widened arithmetic models inclusive bounds even when incrementing the
last emitted int4 would overflow. Zero steps are excluded by the checker. -/
theorem Series.inBounds (s : Series) (i : Nat) (nonzero : s.step ≠ 0) :
    i < s.cardinality ↔
      if 0 < s.step then s.first ≤ s.value i ∧ s.value i ≤ s.stop
      else s.stop ≤ s.value i ∧ s.value i ≤ s.first := by
  have distance : i < s.cardinality ↔ ((i * s.step.natAbs : Nat) : Int) ≤ s.distance := by
    unfold cardinality
    split
    · omega
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Int.natAbs_pos.mpr nonzero)]
      omega
  rw [distance, Int.natCast_mul]
  unfold Series.distance value
  split
  · rename_i pos
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ s.step)]
    have := Int.mul_nonneg (by omega : 0 ≤ (i : Int)) (by omega : 0 ≤ s.step)
    omega
  · have abs : (s.step.natAbs : Int) = -s.step := by omega
    rw [abs, Int.mul_neg]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (i : Int)) (by omega : s.step ≤ 0)
    omega

inductive Target where
  | index
  | repeatText (copies : Nat)
  | random
  deriving Lean.ToJson

def Target.base : Target → ScalarType
  | .index => .int32
  | .repeatText _ => .text
  | .random => .doublePrecision

inductive Cell where
  | integer (value : Int)
  | repeatText (unit : String) (copies : Nat)
  | draw (row column : Nat)
  deriving Lean.ToJson

def Target.emit (row : Nat) (n : Int) (column : Nat) : Target → Cell
  | .index => .integer n
  | .repeatText k => .repeatText (toString n) k
  | .random => .draw row column

structure Population where
  destination : Registration
  series : Series
  targets : List Target

def Population.rowAt (p : Population) (i : Nat) : Option (List Cell) :=
  if i < p.series.cardinality then
    some (p.targets.mapIdx (Target.emit i (p.series.value i))) else none

theorem Population.hasRow (p : Population) (i : Nat) :
    (p.rowAt i).isSome ↔ i < p.series.cardinality := by
  unfold rowAt
  split <;> simp_all

instance : Lean.ToJson Population where
  toJson p := Lean.Json.mkObj [
    ("destination",Lean.toJson p.destination),("series",Lean.toJson p.series),
    ("targets",Lean.toJson p.targets),("cardinality",Lean.toJson p.series.cardinality),
    ("firstRow",Lean.toJson (p.rowAt 0)),("lastRow",Lean.toJson (p.rowAt (p.series.cardinality - 1)))]

private def int4? : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some n else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483647 then some (-(Int.ofNat n)) else none
  | _ => none

private def generator (args : List Advanced.Expr) : Option Series := do
  match ← args.mapM int4? with
  | [first,stop] => return ⟨first,stop,1⟩
  | [first,stop,step] => return ⟨first,stop,step⟩
  | _ => none

private def target (relation column : Name) : Advanced.SelectItem → Option Target
  | .expression (.column ns name none) _ => do
    guard (ns.all (· == relation) && name == column)
    return .index
  | .expression (.call path [.cast (.column ns name none) ⟨.text,[]⟩,.literal (.int n)]) _ => do
    -- A signed int4 needs at most eleven UTF8 bytes in decimal.
    guard (ns.all (· == relation) && name == column && 11*n ≤ 1073741800 &&
      (path == ["repeat"] || path == ["pg_catalog","repeat"]))
    return .repeatText n
  | .expression (.call path []) _ => do
    guard (path == ["random"] || path == ["pg_catalog","random"])
    return .random
  | _ => none

private def compile (q : Advanced.Query) : Option (Series × List Target) := do
  let .select sel := q.body | none
  guard (q == {body := .select {items := sel.items, source := sel.source}} && !sel.items.isEmpty)
  let some (.rangeFunction (.call path args) alias names false false) := sel.source | none
  guard (SetReturningContract.series path && alias.all TableNamespace.idOK && names.all TableNamespace.idOK)
  let scope ← seriesScope? .int32 alias names false
  let [col] := scope.output | none
  return (← generator args, ← sel.items.mapM (target (alias.getD "generate_series") col.name))

private def field (col : OutputColumn) : Option Field := do
  let typ ← match col.type.base with
    | .int32 => some "int4" | .doublePrecision => some "float8" | .text => some "text" | _ => none
  guard (col.collation == col.type.base.defaultCollation)
  return {name := col.name, sqlType := typ, collation := col.collation.map CollationId.label}

private def fresh (ns : Option Name) (name : Name) :=
  ns.all (· == "public") && TableNamespace.idOK name && TableNamespace.idOK ("_" ++ name) &&
    !relationNames.contains name && !catalogNames.contains name && !catalogNames.contains ("_" ++ name)

private def destination (name : Name) (fields : List Field) : Registration :=
  {name,kind := "r",arrayType := "_" ++ name,columns := fields}

inductive Valid : Advanced.Statement → Population → Prop where
  | table (available : fresh ns name = true)
      (plan : compile q = some (series,targets)) (nonzero : series.step ≠ 0)
      (typed : SelectContract.SelectValid .basicV37 [] [] q cols)
      (types : targets.map Target.base = cols.map (·.type.base))
      (stored : MaterializationContract.storedColumnsOk aliases cols = true)
      (attrs : (ViewContract.viewColumns aliases cols).mapM field = some fields)
      (width : fields.length = targets.length) :
      Valid (.materialization (.create false guarded ns name aliases q true))
        ⟨destination name fields,series,targets⟩

/-- The destination contains exactly the indices whose generated numbers
fall between the inclusive endpoints in the direction of the signed step. -/
theorem Valid.rowDomain {cmd p} (checked : Valid cmd p) (i : Nat) :
    (p.rowAt i).isSome ↔
      if 0 < p.series.step then
        p.series.first ≤ p.series.value i ∧ p.series.value i ≤ p.series.stop
      else p.series.stop ≤ p.series.value i ∧ p.series.value i ≤ p.series.first := by
  rw [Population.hasRow]
  apply Series.inBounds
  cases checked with
  | table _ _ nonzero _ _ _ _ _ => exact nonzero

theorem Valid.rowWidth {cmd p} (checked : Valid cmd p) (i : Nat) {row : List Cell}
    (h : p.rowAt i = some row) : row.length = p.destination.columns.length := by
  cases checked with
  | table _ _ _ _ _ _ _ width =>
    unfold Population.rowAt at h
    split at h
    · cases h
      simpa [destination] using width.symm
    · contradiction

def check (cmd : Advanced.Statement) : Option {p // Valid cmd p} :=
  match cmd with
  | .materialization (.create false _guarded ns name aliases q true) => do
    if h : fresh ns name = true then
      match plan : compile q with
      | none => none
      | some (series,targets) =>
        if nonzero : series.step ≠ 0 then
          let cert ← (SelectContract.checkQuery .basicV37 [] [] q).toOption
          if types : targets.map Target.base = cert.output.map (·.type.base) then
            if stored : MaterializationContract.storedColumnsOk aliases cert.output = true then
              match attrs : (ViewContract.viewColumns aliases cert.output).mapM field with
              | none => none
              | some fields =>
                if width : fields.length = targets.length then
                  return ⟨_, .table h plan nonzero cert.valid types stored attrs width⟩
                else none
            else none
          else none
        else none
    else none
  | _ => none

end SQLean.InitialCatalog.SeriesPopulation
