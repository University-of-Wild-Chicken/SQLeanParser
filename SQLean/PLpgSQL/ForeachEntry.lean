import Lean.Data.Json
import SQLean.RoutineContract.Spec

/-! First use of polymorphic PL/pgSQL FOREACH. Resolution of the supplied
array OID precedes the NULL, rank and target checks. Record parameters in a
cached NOTICE plan retain the type seen on the first iteration. -/
namespace SQLean.PLpgSQL.ForeachEntry
open Advanced RoutineContract
open Lean (Json toJson)

inductive Target where
  | integer | ints | record | pair | rows (element : Name)
  deriving BEq

structure Plan where
  target : Target
  slice : Nat

private def targetArray : Target → Bool
  | .ints | .rows _ => true
  | _ => false

/-- PostgreSQL checks rank and the target before constructing an array
iterator. No reachable iteration can affect a rejection at this stage. -/
def Plan.rejects (p : Plan) : Bool :=
  6 < p.slice || targetArray p.target != (p.slice != 0)

theorem Plan.rejects_iff (p : Plan) : p.rejects = true ↔
    ∀ rank : Nat, rank ≤ 6 → p.slice ≤ rank → targetArray p.target ≠ (p.slice != 0) := by
  simp only [rejects,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  constructor
  · rintro (high | mismatch) rank bound fits
    · omega
    · exact mismatch
  · intro all
    by_cases h : p.slice ≤ 6
    · exact Or.inr (all p.slice h (Nat.le_refl _))
    · exact Or.inl (by omega)

private def localName (n : Name) :=
  exactIdentifier n && !n.startsWith "$" && !["found","sqlerrm","sqlstate"].contains n

private def ref (n : Name) := Advanced.Expr.column none n none

private def plan? (r : Routine) : Option Plan := do
  guard (arrayPolymorphic r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.writtenTypes.isEmpty && r.typeColumns.isEmpty && exactIdentifier r.name &&
    r.schema.all exactIdentifier)
  let .plpgsql (.declared declarations (.forEach none dest slice source body .done other)
    .done) := r.body | none
  guard (source == .parameter (.numbered 1) && localName dest && slice ≤ 2147483647)
  let finish (target : Target) (msg : String) (values : List Advanced.Expr) : Option Plan := do
    let p := Plan.mk target slice
    -- The NULL statement is admitted only when no iteration can reach it.
    -- In the other cases the concrete evaluator models each NOTICE.
    guard (body == .raiseMessage .notice msg values .done ||
      (p.rejects && body == .skip .done))
    return p
  if let [second] := other then
    guard (localName second && dest != second && declarations ==
        [.scalar ⟨dest,⟨.int,[]⟩,false,false,none⟩,.scalar ⟨second,⟨.int,[]⟩,false,false,none⟩])
    return ← finish .pair "x = %, y = %" [ref dest,ref second]
  guard other.isEmpty
  let single (target : Target) := finish target "%" [ref dest]
  match declarations with
  | [.recordVar n] =>
    guard (n == dest)
    single .record
  | [.scalar ⟨n,⟨ty,[]⟩,false,false,none⟩] =>
    guard (n == dest)
    match ty with
    | .int => single .integer
    | .array .int => single .ints
    | .array (.named none name) =>
      guard (localName name && slice > 0 && slice ≤ 6)
      single (.rows name)
    | _ => none
  | _ => none

structure Witness (r : Routine) where
  plan : Plan
  source : plan? r = some plan

def certify (r : Routine) : Option (Witness r) :=
  match h : plan? r with
  | none => none
  | some plan => some ⟨plan,h⟩

inductive Element where
  | integer | pair (name : Name)
  deriving BEq

def Cell : Element → Type
  | .integer => Int32
  | .pair _ => Option Int32 × Option Int32

structure Axis where
  lower : Int
  size : Nat

def Axis.legal (a : Axis) : Bool :=
  0 < a.size && a.size ≤ 2147483647 && -2147483648 ≤ a.lower && a.lower + a.size ≤ 2147483647

def volume (axes : List Axis) := (axes.map Axis.size).prod

structure Value (t : Element) where
  axes : List Axis
  cells : List (Option (Cell t))
  bounded : axes.length ≤ 6
  legal : axes.all Axis.legal = true
  rectangular : cells.length = (if axes.isEmpty then 0 else volume axes)

/-- PostgreSQL slices use the trailing dimensions with original bounds.
The flat cells have the last dimension varying fastest. -/
def partition (width : Nat) (cells : List α) : List (List α) :=
  (List.range (cells.length / width)).map fun i => (cells.drop (i * width)).take width

theorem slice_iff (width : Nat) (cells : List α) (i : Nat) :
    (partition width cells)[i]? =
      if i < cells.length / width then some ((cells.drop (i * width)).take width) else none := by
  unfold partition
  rw [List.getElem?_map]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by simp [h]),List.getElem_range]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem sliceCount (width : Nat) (cells : List α) :
    (partition width cells).length = cells.length / width := by simp [partition]

theorem cell_at (width : Nat) (cells : List α) (i j : Nat)
    (row : i < cells.length / width) (col : j < width) :
    (partition width cells)[i]?.bind (fun xs => xs[j]?) = cells[i*width+j]? := by
  rw [slice_iff,ite_eq_left row]
  simp [col]

private def display (x : Option Int32) (missing := "<NULL>") : String :=
  (x.map toString).getD missing

private def tuple (x : Option Int32 × Option Int32) :=
  "(" ++ display x.1 "" ++ "," ++ display x.2 "" ++ ")"

private def braces (render : α → String) : List Axis → List α → String
  | [],xs => (xs.head?.map render).getD ""
  | _::tail,xs => "{" ++ String.intercalate "," ((partition (volume tail) xs).map
      (braces render tail)) ++ "}"

private def format (render : α → String) (axes : List Axis) (xs : List α) : String :=
  let bounds := if axes.all (·.lower == 1) then "" else
    String.join (axes.map (fun a => s!"[{a.lower}:{a.lower + (a.size : Int) - 1}]")) ++ "="
  bounds ++ braces render axes xs

structure Trace where
  notices : List String
  error : Option String := none

def failed (code : String) : Trace := ⟨[],some code⟩

/-- A scalar cannot initialize a non-null record. A NULL datum assigns
SQL NULL to the whole target. A list of scalar targets remains int4-typed.
For a single record the NOTICE plan binds either RECORD or the concrete
row type on its first call and requires it thereafter. -/
def Row : Type := Option Int32 × Option Int32

def emit (pair : Bool) (row : Option Row) : String :=
  if pair then
    let (x,y) := row.getD (none,none)
    "x = " ++ display x ++ ", y = " ++ display y
  else (row.map tuple).getD "<NULL>"

def records (pair : Bool) (xs : List (Option Row)) : Trace :=
  let firstNull := xs.head?.join.isNone
  let kept := xs.takeWhile (fun x => pair || x.isNone == firstNull)
  ⟨kept.map (emit pair),if kept.length == xs.length then none else some "42804"⟩

private theorem prefixLength (test : α → Bool) (xs : List α) :
    (xs.takeWhile test).length = xs.length ↔ ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil => simp [List.takeWhile]
  | cons x xs ih =>
    by_cases ok : test x
    · simp [List.takeWhile,ok,ih]
    · simp [List.takeWhile,ok]

/-- All whole-record notices are printable exactly when their parameter
type stays fixed. NULL fields inside a present row do not change its type. -/
theorem recordPlan (xs : List (Option Row)) :
    (records false xs).error = none ↔ ∀ x ∈ xs, x.isNone = xs.head?.join.isNone := by
  simp [records,prefixLength]

theorem scalarTargets (xs : List (Option Row)) :
    records true xs = ⟨xs.map (emit true),none⟩ := by
  have all : xs.takeWhile (fun _ => true) = xs := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [List.takeWhile,ih]
  simp [records,all]

theorem recordChange (x : Row) (rest : List (Option Row)) :
    records false (none :: some x :: rest) = ⟨["<NULL>"],some "42804"⟩ ∧
    records false (some x :: none :: rest) = ⟨[tuple x],some "42804"⟩ := by
  simp [records,emit]
  exact ⟨rfl,rfl⟩

private def scalarRows (pair : Bool) (xs : List (Option Int32)) : Trace :=
  let kept := xs.takeWhile Option.isNone
  ⟨kept.map (fun _ => emit pair none),if kept.length == xs.length then none else some "42804"⟩

theorem scalarRecord (xs : List (Option Int32)) (pair : Bool) :
    (scalarRows pair xs).error = none ↔ ∀ x ∈ xs, x = none := by
  simp [scalarRows,prefixLength]

/-- Only matching scalar and slice assignments are in the contract.
Record and list targets may also see scalar elements and fail at the
first non-null datum. -/
def Plan.admits (plan : Plan) : Element → Bool
  | .integer => match plan.target with | .rows _ => false | _ => true
  | .pair name => match plan.target with
    | .rows n => n == name
    | .integer => plan.slice > 0
    | .ints => plan.rejects
    | _ => true

private def slices (plan : Plan) (v : Value t) (showCell : Option (Cell t) → String) : Trace :=
  let axes := v.axes.drop (v.axes.length - plan.slice)
  ⟨(partition (volume axes) v.cells).map (format showCell axes),none⟩

private def visit (p : Plan) : (t : Element) → Value t → Trace
  | .integer,v =>
    match p.target with
    | .record | .pair => scalarRows (p.target == .pair) v.cells
    | .integer => ⟨v.cells.map (fun x => display x),none⟩
    | _ => slices p v (fun x => display x "NULL")
  | .pair _,v =>
    match p.target with
    | .record | .pair => records (p.target == .pair) v.cells
    | _ => slices p v (fun x => (x.map (fun y => "\"" ++ tuple y ++ "\"")).getD "NULL")

def run (p : Plan) (t : Element) (input : Option (Value t)) : Trace :=
  match input with
  | none => failed "22004"
  | some v =>
    if p.slice > v.axes.length then failed "2202E"
    else if targetArray p.target != (p.slice != 0) then failed "42804"
    else visit p t v

theorem nullFirst (p : Plan) (t : Element) : run p t none = failed "22004" := rfl

theorem rankFirst (p : Plan) (v : Value t) (small : v.axes.length < p.slice) :
    run p t (some v) = failed "2202E" := by simp [run,small]

theorem scalarSlice (v : Value t) (n : Nat) (positive : 0 < n) (fits : n ≤ v.axes.length) :
    run ⟨.integer,n⟩ t (some v) = failed "42804" := by
  simp [run,targetArray,Nat.not_lt.mpr fits,Nat.ne_of_gt positive]

/-- An unknown argument value may hide the first SQLSTATE without
hiding the fact of failure. This partition requires no cell data. -/
def Plan.failure (p : Plan) : Option Nat → String
  | none => "22004"
  | some rank => if p.slice > rank then "2202E" else "42804"

def Plan.possibleErrors (p : Plan) : List String :=
  ["22004"] ++ (if 0 < p.slice then ["2202E"] else []) ++
    (if p.slice ≤ 6 then ["42804"] else [])

private theorem Plan.errorRanks (p : Plan) (code : String) :
    code ∈ p.possibleErrors ↔
      ∃ rank : Option Nat, (∀ n ∈ rank, n ≤ 6) ∧ p.failure rank = code := by
  simp only [possibleErrors,List.mem_append,List.mem_singleton]
  constructor
  · rintro ((rfl | short) | fits)
    · exact ⟨none,by simp,rfl⟩
    · split at short
      · rename_i h
        simp at short
        exact ⟨some 0,by simp,by simp [failure,h,short]⟩
      · simp at short
    · split at fits
      · rename_i h
        simp at fits
        exact ⟨some p.slice,by simp [h],by simp [failure,fits]⟩
      · simp at fits
  · rintro (⟨_|rank,bound,rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · simp at bound
      by_cases h : rank < p.slice
      · have h' : 0 < p.slice := by omega
        simp [failure,h,h']
      · have h' : p.slice ≤ 6 := by omega
        simp [failure,h,h']

structure Rejection (r : Routine) where
  witness : Witness r
  rejected : witness.plan.rejects = true

def Witness.rejection? (w : Witness r) : Option (Rejection r) :=
  if h : w.plan.rejects then some ⟨w,h⟩ else none

theorem Rejection.exact (c : Rejection r) (t : Element) (input : Option (Value t)) :
    run c.witness.plan t input =
      failed (c.witness.plan.failure (input.map fun v => v.axes.length)) := by
  cases input with
  | none => rfl
  | some v =>
    by_cases h : v.axes.length < c.witness.plan.slice
    · simp [run,Plan.failure,h]
    · have mismatch := c.witness.plan.rejects_iff.mp c.rejected v.axes.length
        v.bounded (Nat.le_of_not_gt h)
      simp [run,Plan.failure,h,mismatch]

/-- Each advertised code has a concrete legal input of *every*
element type. The converse holds even for arbitrary bounds and cells. -/
theorem Rejection.possibleErrors_exact (c : Rejection r) (t : Element) (code : String) :
    code ∈ c.witness.plan.possibleErrors ↔
      ∃ input : Option (Value t), run c.witness.plan t input = failed code := by
  rw [Plan.errorRanks]
  constructor
  · rintro ⟨_|rank, bound, rfl⟩
    · exact ⟨none,rfl⟩
    · simp at bound
      let axes : List Axis := List.replicate rank ⟨1,1⟩
      let cells : List (Option (Cell t)) :=
        List.replicate (if axes.isEmpty then 0 else volume axes) none
      have legal : axes.all Axis.legal = true := by
        apply List.all_eq_true.mpr
        intro a ha
        simp [axes,List.mem_replicate] at ha
        rw [ha.2]
        decide
      let v : Value t := ⟨axes,cells,by simpa [axes] using bound,legal,by simp [cells]⟩
      exact ⟨some v,by rw [c.exact]; simp [v,axes]⟩
  · rintro ⟨input, h⟩
    rw [c.exact] at h
    refine ⟨input.map (fun v => v.axes.length),?_,by simpa [failed] using h⟩
    cases input with
    | none => simp
    | some v => simpa using v.bounded

theorem noIterations (t : Element) (v : Value t) (empty : v.axes = []) :
    run ⟨.record,0⟩ t (some v) = ⟨[],none⟩ := by
  have h := v.rectangular
  simp [empty] at h
  cases t <;> simp [run,visit,scalarRows,records,targetArray,h] <;> exact ⟨rfl,rfl⟩

private def integer? : Json → Option Int32
  | .num ⟨n,0⟩ =>
    if -2147483648 ≤ n && n ≤ 2147483647 then some (Int32.ofInt n) else none
  | _ => none

private def nullable? (j : Json) : Option (Option Int32) :=
  if j == .null then some none else some <$> integer? j

private def cell? (j : Json) : (t : Element) → Option (Option (Cell t))
  | .integer => nullable? j
  | .pair _ => do
    if j == .null then return none
    let .arr #[x,y] := j | none
    return some (← nullable? x, ← nullable? y)

def decode? (t : Element) (j : Json) : Option (Option (Value t)) := do
  if j == .null then return none
  let bounds ← (j.getObjValAs? (List Int) "lowerBounds").toOption
  let dims ← (j.getObjValAs? (List Nat) "dimensions").toOption
  let .arr raw ← (j.getObjVal? "cells").toOption | none
  guard (j == Json.mkObj [("lowerBounds",toJson bounds),("dimensions",toJson dims),("cells",.arr raw)] &&
    raw.size ≤ 2048 && bounds.length == dims.length)
  let axes := List.zipWith Axis.mk bounds dims
  let cells ← raw.toList.mapM (fun x => cell? x t)
  if bounded : axes.length ≤ 6 then
    if legal : axes.all Axis.legal = true then
      if rectangular : cells.length = (if axes.isEmpty then 0 else volume axes) then
        return some ⟨axes,cells,bounded,legal,rectangular⟩
  none

def composite (i : ArrayInvocation) : Bool :=
  (i.descriptor?).isSome && i.schema == "public" && exactIdentifier i.name &&
    [i.elementOid,i.arrayOid,i.relationOid].all (· ≥ 16384) &&
    [i.elementOid,i.arrayOid,i.relationOid].Nodup &&
    i.attributes.map (·.number) == [1,2] && i.attributes.all (fun a => a.typeOid == 23)

private def input? [Lean.ToJson ArrayInvocation] (doc : Json) (descriptor : Option ArrayInvocation) :
    Option ((t : Element) × Option (Value t)) := do
  let raw ← (doc.getObjVal? "plpgsqlForeachArray").toOption
  let keys := [("tables",.arr #[]),("plpgsqlForeachArray",raw)]
  if let some i := descriptor then
    guard (doc == Json.mkObj (("plpgsqlArrayInvocation",toJson i)::keys) && composite i)
    return ⟨.pair i.name,← decode? (.pair i.name) raw⟩
  guard (doc == Json.mkObj (("routineInvocationTypes",toJson ["integer[]"])::keys))
  return ⟨.integer,← decode? .integer raw⟩

def conditions : List String := [
  "First invocation of the installed PL/pgSQL function in a fresh session. Use PostgreSQL 16.15 ordinary stock operations and input/output procedures with sufficient resources.",
  "The evaluated argument, lower bounds and row-major cells are exact. The optional public composite descriptor comes from the visible PostgreSQL catalogs, with no dropped attributes or shadowing."]

def Plan.fields (p : Plan) : List (String × Json) :=
  let target := match p.target with
    | .integer => "integer"
    | .ints => "integer[]"
    | .record => "record"
    | .pair => "integer,integer"
    | .rows n => n ++ "[]"
  [("slice",toJson p.slice),("target",toJson target)]

def rejectionConditions : List String := [
  "The installed PL/pgSQL function enters this FOREACH with a resolved PostgreSQL array argument. The argument may be NULL. Use stock PostgreSQL 16.15, unshadowed built-in types and sufficient resources."]

def Rejection.report (c : Rejection r) : Json :=
  let p := c.witness.plan
  Json.mkObj (p.fields ++ [("stage",toJson "function-invocation"),("scope",toJson "every-array"),
    ("possibleSqlstates",toJson p.possibleErrors),("iterations",toJson 0),("notices",.arr #[])])

def Plan.openReport (p : Plan) : Json :=
  Json.mkObj (p.fields ++ [("kind",toJson "foreach-array"),("stage",toJson "function-invocation"),
    ("invocation",toJson "unresolved"),("conditions",toJson conditions),
    ("obligations",toJson ["Resolve the argument to integer[] or a named array of two-integer composite rows compatible with the loop target. Supply a matching visible type for a named array variable.",
      "Provide up to six dimensions and 2048 cells. A NULL array raises 22004 before rank 2202E and target 42804 checks. Empty arrays have rank zero.",
      "A record NOTICE retains the first datum type for the duration of this call. Mixing a NULL datum with a named row can fail with 42804 after earlier notices."])])

variable [Lean.ToJson ArrayInvocation]

structure Execution (r : Routine) where
  witness : Witness r
  element : Element
  compatible : witness.plan.admits element = true
  value : Option (Value element)
  source : Json
  descriptor : Option ArrayInvocation
  decoded : input? source descriptor = some ⟨element,value⟩

def execute? (w : Witness r) (doc : Json) (descriptor : Option ArrayInvocation) :
    Option (Execution r) := do
  match h : input? doc descriptor with
  | some ⟨t,v⟩ =>
    if fits : w.plan.admits t then return ⟨w,t,fits,v,doc,descriptor,h⟩
    none
  | none => none

def Execution.trace (e : Execution r) := run e.witness.plan e.element e.value

def Execution.report (e : Execution r) : Json :=
  Json.mkObj (e.witness.plan.fields ++ [("notices",toJson e.trace.notices),
    ("inputRank",toJson (e.value.map fun v => v.axes.length)),("sqlstate",toJson (e.trace.error.getD "00000"))])

end SQLean.PLpgSQL.ForeachEntry
