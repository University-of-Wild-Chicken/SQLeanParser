import SQLean.PLpgSQL.BodyTransfer
import SQLean.PLpgSQL.Spec
import SQLean.SelectContract.StockOperators

/-! A typed relation scan for PL/pgSQL row-returning programs. Resolve
unqualified references before the first fetch. Check the result descriptor
only on RETURN NEXT. The table can have a different live attribute order
from the two expressions in the query. -/
namespace SQLean.PLpgSQL.ScanTransfer
open Advanced SelectContract BodyTransfer
open Lean (Json toJson)

abbrev Rows := List (List Json)

private def integral (v : Json) (bound : Int) : Bool := Id.run do
  let .ok n := v.getInt? | return false
  return v == toJson n && -bound ≤ n && n < bound

private def text (v : Json) (width : Option Nat) (fixed : Bool) : Bool := Id.run do
  let .ok s := v.getStr? | return false
  unless !s.contains '\x00' && s.utf8ByteSize ≤ 1048576 do return false
  let some n := width | return true
  return 0 < n && n ≤ 10485760 && if fixed then s.length == n else s.length ≤ n

def scalar (t : ScalarType) (v : Json) : Bool :=
  match t with
  | .smallInt => v == .null || integral v 32768
  | .int32 => v == .null || integral v 2147483648
  | .int64 => v == .null || integral v 9223372036854775808
  | .text | .varchar [] => v == .null || text v none false
  | .varchar [n] => v == .null || text v (some n) false
  | .char [n] => v == .null || text v (some n) true
  | .bool => v == .null || v.getBool?.isOk
  | _ => false

/-- Supplied arrays have one-based lower bounds. JSON null denotes an
absent value or a NULL cell. A matrix cannot contain an absent subarray.
Only the outermost array can be empty. -/
inductive Shape (t : ScalarType) : Json → List Nat → Prop where
  | leaf (known : scalar t v = true) : Shape t v []
  | axis (nonempty : xs.toList ≠ []) (same : ∀ x ∈ xs.toList, Shape t x tail) :
      Shape t (.arr xs) (xs.toList.length :: tail)

def shape? (t : ScalarType) : Nat → Json → Option (List Nat)
  | 0,v => if scalar t v then some [] else none
  | depth+1,v => do
    match v with
    | .arr xs =>
      let a :: rest := xs.toList | none
      let tail ← shape? t depth a
      guard (rest.all fun x => decide (shape? t depth x = some tail))
      return xs.toList.length :: tail
    | _ => if scalar t v then some [] else none

theorem rectangular (h : shape? t n v = some dims) :
    Shape t v dims ∧ dims.length ≤ n := by
  induction n generalizing v dims with
  | zero =>
    simp only [shape?] at h
    split at h
    · cases h
      exact ⟨.leaf (by assumption),by simp⟩
    · contradiction
  | succ n ih =>
    cases v <;> simp only [shape?] at h
    case arr xs =>
      cases elems : xs.toList with
      | nil => simp [elems] at h
      | cons a rest =>
        simp [elems,guard,Option.bind_eq_some_iff,Alternative.failure] at h
        obtain ⟨tail,first,same,rfl⟩ := h
        obtain ⟨head,bound⟩ := ih first
        constructor
        · simpa [elems] using Shape.axis (xs := xs) (tail := tail) (t := t) (by simp [elems]) (by
            intro x mem
            rw [elems] at mem
            rcases List.mem_cons.mp mem with rfl | later
            · exact head
            · exact (ih (same x later)).1)
        · simpa using bound
    all_goals
      split at h
      · cases h
        exact ⟨.leaf (by assumption),by simp⟩
      · contradiction

def supports (t : ScalarType) (v : Json) : Bool :=
  match t with
  | .array e =>
    scalar e .null && (v == .null || v == .arr #[] ||
      (shape? e 6 v).any (fun dimensions => !dimensions.isEmpty))
  | _ => scalar t v

def scans? (columns : List OutputColumn) (doc : Json) : Option (List Rows) := do
  let scans ← (doc.getObjValAs? (List Rows) "scans").toOption
  guard (doc == Json.mkObj [("scans",toJson scans)] &&
    (columns.map (·.name)).eraseDups.length == columns.length)
  guard (scans.all fun rows => rows.all fun row => row.length == columns.length &&
    (columns.zip row).all fun (c,v) => supports c.type.base v)
  return scans

theorem typed (h : scans? columns doc = some streams) (src : rows ∈ streams)
    (hit : row ∈ rows) :
    row.length = columns.length ∧
      ∀ c v, (c,v) ∈ columns.zip row → supports c.type.base v = true := by
  simp [scans?,guard,Option.bind_eq_some_iff,Alternative.failure] at h
  obtain ⟨_,_,_,ok,rfl⟩ := h
  exact ok rows src row hit

/-- System attributes and whole-row references do not denote a missing
ordinary field. Leave them to a wider binding context. -/
def ordinary (table name : Name) : Bool :=
  name != table && !["ctid","tableoid","xmin","xmax","cmin","cmax"].contains name &&
    !name.startsWith "$" && name.utf8ByteSize ≤ 63

def find? (columns : List OutputColumn) (n : Name) : Option (OutputColumn × Nat) :=
  columns.zipIdx.find? fun c => c.1.name == n

/-- A resolved column always points to a physical slot of a complete
supplied row. A missing value cannot masquerade as a SQL NULL. -/
theorem located {row : List Json} (lookup : find? columns n = some (c,i))
    (complete : row.length = columns.length) :
    c.name = n ∧ ∃ v, row[i]? = some v := by
  have h := List.find?_some lookup
  have idx := List.mem_of_find?_eq_some lookup
  have member : i ∈ columns.zipIdx.map Prod.snd := List.mem_map.mpr ⟨(c,i),idx,rfl⟩
  have limit : i < columns.length := by simpa [List.zipIdx_map_snd] using member
  have width : i < row.length := by omega
  exact ⟨by simpa using h, _, List.getElem?_eq_getElem width⟩

inductive Source where
  | variable (n : Nat)
  | field (col : OutputColumn) (i : Nat)

def Source.type : Source → ScalarType
  | .variable _ => .int64
  | .field col _ => col.type.base

def Source.read (row : List Json) : Source → Json
  | .variable n => toJson n
  | .field _ i => row[i]?.getD .null

/-- A reference reads the cell at its bound ordinal in a checked
scan. The fallback in Source.read is unreachable for every such row. -/
theorem read_field (lookup : find? columns n = some (c,i))
    (scans : scans? columns doc = some streams) (src : rows ∈ streams)
    (hit : row ∈ rows) :
    row[i]? = some (Source.read row (.field c i)) ∧
    supports c.type.base (Source.read row (.field c i)) = true := by
  have checked := typed scans src hit
  obtain ⟨_,v,atSlot⟩ := located lookup checked.1
  have found : columns[i]? = some c :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some lookup)
  have both : (columns.zip row)[i]? = some (c,v) :=
    List.getElem?_zip_eq_some.mpr ⟨found,atSlot⟩
  have supported := checked.2 _ _ (List.mem_of_getElem? both)
  simp [Source.read,atSlot,supported]

structure Projection where
  first : Source
  second : Source

/-- The local bigint is available even when the table lacks that column.
A conflict arises only if both namespaces supply a binding. -/
def choose (p : Conflict) : Option (OutputColumn × Nat) → Except String Source
  | none => .ok (.variable p.value)
  | some (col,i) => match p.mode with
    | .error => .error "42702"
    | .useVariable => .ok (.variable p.value)
    | .useColumn => .ok (.field col i)

def resolve (p : Conflict) (columns : List OutputColumn) : Except String Projection := do
  let first ← choose p (find? columns p.first)
  let some (col,i) := find? columns p.second | .error "42703"
  return ⟨first,.field col i⟩

theorem ambiguous_iff (p : Conflict) (columns : List OutputColumn) :
    resolve p columns = .error "42702" ↔
      (find? columns p.first).isSome = true ∧ p.mode = .error := by
  cases a : find? columns p.first <;> cases b : find? columns p.second <;>
    cases m : p.mode <;> simp [resolve,choose,a,b,m,Except.bind,Bind.bind,Except.pure,Pure.pure]

/-- Every successful projection reads exactly the second requested
column. Its first expression reads either the local constant or the
first requested column, regardless of their physical order. -/
theorem resolved_sources (h : resolve p columns = .ok plan) :
    (plan.first = .variable p.value ∨
      ∃ c i, find? columns p.first = some (c,i) ∧ plan.first = .field c i) ∧
    ∃ c i, find? columns p.second = some (c,i) ∧ plan.second = .field c i := by
  cases a : find? columns p.first <;> cases b : find? columns p.second <;>
    cases m : p.mode <;>
    simp [resolve,choose,a,b,m,Except.bind,Bind.bind,Except.pure,Pure.pure] at h <;>
    subst plan <;> simp

def Projection.fields (p : Projection) : List OutputColumn :=
  [p.first,p.second].map fun slot => ⟨"",⟨slot.type,true⟩,none⟩

def Projection.emit (p : Projection) (row : List Json) :=
  [p.first.read row,p.second.read row]

def transfer (p : Projection) (cols : List OutputColumn) (rows : Rows) : Except String Rows :=
  if rows.isEmpty || rowResultAccepts (.named cols) p.fields then .ok (rows.map p.emit)
  else .error "42804"

theorem mismatch_iff (p : Projection) (cols : List OutputColumn) (rows : Rows) :
    transfer p cols rows = .error "42804" ↔
      rows ≠ [] ∧ rowResultAccepts (.named cols) p.fields = false := by
  cases rows <;> simp [transfer]

def evaluate (p : Conflict) (cols : List OutputColumn) (rows : Rows) : Except String Rows :=
  (resolve p cols).bind fun plan => transfer plan cols rows

theorem name_first (h : resolve p cols = .error state) (rows : Rows) :
    evaluate p cols rows = .error state := by rw [evaluate,h]; rfl

theorem emitted (h : resolve p cols = .ok plan)
    (compatible : rowResultAccepts (.named cols) plan.fields = true) (rows : Rows) :
    evaluate p cols rows = .ok (rows.map plan.emit) := by
  simp [evaluate,h,Except.bind,transfer,compatible]

theorem preserves_count (accepted : evaluate p cols rows = .ok output) :
    output.length = rows.length := by
  cases h : resolve p cols with
  | error e => simp [evaluate,h,Except.bind] at accepted
  | ok plan =>
    simp only [evaluate,h,Except.bind,transfer] at accepted
    split at accepted
    · cases accepted
      simp
    · contradiction

/-- A concrete equality candidate accepts two arguments by implicit cast. -/
def applicable (t : ScalarType) (op : FunctionOverload) : Bool :=
  match op.inputs with
  | [a,b] => implicitCast t a && implicitCast .int32 b
  | _ => false

/-- Restrict negative lookup to closed built-in pairs. For arrays the
polymorphic equality operator requires two arrays and the parameter
has the concrete int4 OID. User casts and operators are excluded. -/
def noEquality (t : ScalarType) : Bool :=
  (t.isArray && scalar t.arrayElement .null ||
    [ScalarType.bool,.text,.varchar [],.char []].contains t.unmodified) &&
  (equalityOverload (.known ⟨t,true⟩) (.known ⟨.int32,true⟩)).isNone &&
  (exactOperatorCatalog "=").all fun op => !applicable t.unmodified op

theorem excludes (refused : noEquality t = true) (mem : op ∈ exactOperatorCatalog "=") :
    applicable t.unmodified op = false := by
  unfold noEquality at refused
  simp only [Bool.and_eq_true] at refused
  simpa using List.all_eq_true.mp refused.2 _ mem

def integerKey (t : ScalarType) : Bool :=
  [ScalarType.smallInt,.int32,.int64].contains t &&
    (exactOperatorCatalog "=").any fun op => decide (op.inputs = [t,.int32] ∧ op.output = .bool)

theorem exactKey (ok : integerKey t = true) :
    FunctionOverload.mk [t,.int32] .bool ∈ exactOperatorCatalog "=" := by
  simp only [integerKey,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨args,out⟩,mem,rfl,rfl⟩ := ok.2
  exact mem

/-- SQL equality against an int4 parameter. A NULL key has no matches
even when the row also contains a NULL in this slot. -/
def matching (idx : Nat) (key : Option Int) (rows : Rows) : Rows :=
  match key with
  | none => []
  | some n => rows.filter fun row => (row[idx]?.bind (·.getInt?.toOption)) == some n

theorem nullKey (idx : Nat) (rows : Rows) : matching idx none rows = [] := rfl

theorem firstMatch {row : List Json} (hit : row[idx]?.bind (·.getInt?.toOption) = some n) :
    (matching idx (some n) (row :: rows)).head? = some row := by
  simp [matching,hit]

end SQLean.PLpgSQL.ScanTransfer
