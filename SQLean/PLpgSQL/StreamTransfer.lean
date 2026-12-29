import SQLean.PLpgSQL.RowSequence
import SQLean.PLpgSQL.ScanTransfer

/-! A RETURN NEXT expression evaluates before the result tuple is
checked. A RETURN QUERY instead resolves the SELECT and starts the
tuplestore receiver before evaluating the first projected expression.
These rules concern invocations of the two typed stream plans. -/
namespace SQLean.PLpgSQL.StreamTransfer
open Advanced SelectContract SequenceContract RowSequence
open Lean (Json toJson FromJson ToJson)

abbrev Rows := ScanTransfer.Rows
abbrev Outcome := Except String Rows

def fields (types : List ScalarType) : List OutputColumn :=
  types.map fun t => ⟨"",⟨t,true⟩,none⟩

def acceptsNext (columns : List OutputColumn) : Bool :=
  rowResultAccepts (.named columns) (fields [.int32,.int64])

def attempts (fits : Bool) (indices : List Int) : Nat :=
  if fits then indices.length else min indices.length 1

def pairs (indices values : List Int) : Rows :=
  (indices.zip values).map fun (i,v) => [toJson i,toJson v]

def deliver (fits : Bool) (indices values : List Int) : Outcome :=
  if fits || indices.isEmpty then .ok (pairs indices values) else .error "42804"

def run (fits : Bool) (indices : List Int) (p : Parameters) : Outcome × Trace :=
  let trace := RowSequence.take (attempts fits indices) p
  (if trace.exhausted then .error "2200H" else deliver fits indices trace.values,trace)

/-- Operational ordering for a non-NULL bounded loop. A descriptor
error never suppresses an error evaluating the nextval expression.
Even the first successful evaluation commits its sequence advance. -/
inductive Loop : Bool → List Int → Parameters → Outcome → Trace → Prop where
  | empty : Loop fits [] p (.ok []) ⟨p,[],false⟩
  | exhausted (limit : next? p = none) :
      Loop fits (i::xs) p (.error "2200H") ⟨p,[],true⟩
  | mismatch (step : next? p = some v) :
      Loop false (i::xs) p (.error "42804") ⟨save p v,[v],false⟩
  | emit (step : next? p = some v) (rest : Loop true xs (save p v) (.ok rows) t) :
      Loop true (i::xs) p (.ok ([toJson i,toJson v]::rows)) (cons v t)
  | fail (step : next? p = some v) (rest : Loop true xs (save p v) (.error code) t) :
      Loop true (i::xs) p (.error code) (cons v t)

private def prepend (i v : Int) (result : Outcome × Trace) : Outcome × Trace :=
  (result.1.map ([toJson i,toJson v] :: ·),cons v result.2)

private theorem running (step : next? p = some v) :
    run true (i::xs) p = prepend i v (run true xs (save p v)) := by
  simp only [run,attempts,↓reduceIte,List.length_cons,RowSequence.take,step,
    prepend,cons,deliver,pairs,Bool.true_or]
  split <;> rfl

private theorem empty : run fits [] p = (.ok [],⟨p,[],false⟩) := by
  cases fits <;> rfl

private theorem limit (h : next? p = none) :
    run fits (i::xs) p = (.error "2200H",⟨p,[],true⟩) := by
  cases fits <;> simp [run,attempts,RowSequence.take,h]

private theorem mismatch (h : next? p = some v) :
    run false (i::xs) p = (.error "42804",⟨save p v,[v],false⟩) := by
  simp [run,attempts,RowSequence.take,h,cons,deliver]

/-- The bounded evaluator and one-step semantics agree in both
directions on every result or SQLSTATE and every sequence effect. -/
theorem loop_iff :
    Loop fits xs p result trace ↔ run fits xs p = (result,trace) := by
  constructor
  · intro proof
    induction proof with
    | empty => exact empty
    | exhausted h => exact limit h
    | mismatch h => exact mismatch h
    | emit h _ ih | fail h _ ih => rw [running h,ih]; rfl
  · induction xs generalizing p result trace fits with
    | nil => rw [empty]; rintro h; cases h; exact .empty
    | cons i xs ih =>
      cases step : next? p with
      | none => rw [limit step]; rintro h; cases h; exact .exhausted step
      | some v =>
        cases fits with
        | false => rw [mismatch step]; rintro h; cases h; exact .mismatch step
        | true =>
          obtain ⟨out,t,h⟩ : ∃ out t, run true xs (save p v) = (out,t) := ⟨_,_,rfl⟩
          rw [running step,h]
          cases out with
          | ok rows => intro e; cases e; exact .emit step (ih h)
          | error code => intro e; cases e; exact .fail step (ih h)

theorem first_effect (reject : Loop fits xs p (.error "42804") t) :
    fits = false ∧ xs ≠ [] ∧ ∃ v, next? p = some v ∧ t = ⟨save p v,[v],false⟩ := by
  have h := loop_iff.mp reject
  cases xs with
  | nil => simp [empty] at h
  | cons i xs =>
    cases step : next? p with
    | none => simp [limit step] at h
    | some v =>
      cases fits with
      | false => simp [mismatch step] at h; subst t; simp
      | true => simp only [run,deliver,Bool.true_or,↓reduceIte] at h; split at h <;> simp at h

theorem Loop.trace_valid (h : Loop fits indices p result t) (valid : p.legal = true) :
    t.after.legal = true ∧ t.after = (t.values.reverse.head?.map (save p)).getD p := by
  have h' : Calls (attempts fits indices) p t :=
    takes_iff.mpr (congrArg Prod.snd (loop_iff.mp h))
  exact ⟨h'.preserves valid,h'.final_state⟩

/-- Lookup only occurs after the first iteration is entered. A table
observation denotes a readable ordinary heap in place of the sequence. -/
def lookup? (seq : Name) (src : Json) : Option String :=
  let fact (k : String) := Json.mkObj [("sequence",toJson seq),("lookup",toJson k)]
  if src == fact "absent" then some "42P01"
  else if src == fact "table" then some "42809"
  else none

def beforeNext (nullBound : Bool) (indices : List Int) (lookupError : String) : Outcome :=
  if nullBound then .error "22004"
  else if indices.isEmpty then .ok []
  else .error lookupError

structure Signature where
  argumentOid : Nat
  resultOid : Nat
  deriving FromJson, ToJson

structure Candidate where
  input : ScalarType
  output : ScalarType
  deriving BEq, DecidableEq

private def supported? : Nat → Option ScalarType
  | 16 => some .bool | 20 => some .int64 | 21 => some .smallInt | 23 => some .int32
  | 25 => some .text | 1043 => some (.varchar [])
  | 1000 => some (.array .bool) | 1005 => some (.array .smallInt)
  | 1007 => some (.array .int32) | 1009 => some (.array .text)
  | 1015 => some (.array (.varchar [])) | 1016 => some (.array .int64)
  | _ => none

def candidate? (s : Signature) : Option Candidate := do
  let arg ← match s.argumentOid with
    | 1042 => pure (.char [])
    | 17 => pure .bytea
    | oid => supported? oid
  return ⟨arg,← supported? s.resultOid⟩

def exact (c : Candidate) : Bool := decide (c.input = .text)

def compatible (c : Candidate) : Bool := implicitCast .text c.input

/-- The expression x::text has one known input. Text is the only
preferred string candidate in this fragment. After exact matching,
the only nonidentical implicit destinations are varchar and bpchar. -/
def resolve (cs : List Candidate) : Except String ScalarType :=
  match cs.find? exact with
  | some c => .ok c.output
  | none =>
    match cs.filter compatible with
    | [] => .error "42883"
    | [c] => .ok c.output
    | _ => .error "42725"

theorem exact_wins (h : cs.find? exact = some c) : resolve cs = .ok c.output := by
  simp [resolve,h]

theorem absent_iff :
    resolve cs = .error "42883" ↔ ∀ c ∈ cs, compatible c = false := by
  have noMatch : cs.filter compatible = [] ↔ ∀ c ∈ cs, compatible c = false := by
    simp
  rw [← noMatch]
  cases h : cs.find? exact with
  | some c =>
    have key : c.input = .text := by simpa [exact] using List.find?_some h
    have mem : c ∈ cs.filter compatible :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some h,by rw [compatible,key]; rfl⟩
    simp [exact_wins h,List.ne_nil_of_mem mem]
  | none =>
    simp only [resolve,h]
    cases cs.filter compatible with
    | nil => simp
    | cons a rest => cases rest <;> simp

theorem ambiguous_iff :
    resolve cs = .error "42725" ↔ cs.find? exact = none ∧ 2 ≤ (cs.filter compatible).length := by
  cases h : cs.find? exact with
  | some c => simp [exact_wins h]
  | none =>
    simp only [resolve,h]
    cases cs.filter compatible with
    | nil => simp
    | cons a rest => cases rest <;> simp

def prepare (cs : List Candidate) (columns : List OutputColumn) : Except String ScalarType :=
  (resolve cs).bind fun t =>
    if rowResultAccepts (.named columns) (fields [t,.int32,.bool]) then .ok t
    else .error "42804"

theorem prepared_iff : prepare cs columns = .ok t ↔
    resolve cs = .ok t ∧ rowResultAccepts (.named columns) (fields [t,.int32,.bool]) = true := by
  cases h : resolve cs with
  | error => simp [prepare,h,Except.bind]
  | ok u =>
    simp only [prepare,h,Except.bind]
    split <;> simp_all <;> rintro rfl <;> assumption

abbrev Observations := List (String × Json)

def emit (keys : List Int) (calls : Observations) : Rows :=
  (keys.zip calls).map fun (i,(_,v)) => [v,toJson i,toJson (decide (i > 0))]

def project (cs : List Candidate) (columns : List OutputColumn) (keys : List Int)
    (calls : Observations) : Option Outcome :=
  match prepare cs columns with
  | .error code => if calls.isEmpty then some (.error code) else none
  | .ok t =>
    if calls.map Prod.fst == keys.map toString &&
        calls.all (fun c => ScanTransfer.supports t c.2) then some (.ok (emit keys calls))
    else none

theorem no_calls (error : prepare cs columns = .error state) :
    project cs columns keys calls = some result ↔ calls = [] ∧ result = .error state := by
  cases calls <;> simp [project,error,eq_comm]

theorem successful_iff :
    project cs columns keys calls = some (.ok rows) ↔
      ∃ t, resolve cs = .ok t ∧ rowResultAccepts (.named columns) (fields [t,.int32,.bool]) = true ∧
        calls.map Prod.fst = keys.map toString ∧ (∀ x ∈ calls, ScanTransfer.supports t x.2 = true) ∧
        rows = emit keys calls := by
  simp only [← and_assoc,← prepared_iff]
  cases h : prepare cs columns with
  | error => cases calls <;> simp [project,h]
  | ok t => simp [project,h,and_assoc,eq_comm (a := rows)]

theorem cardinality (h : project cs columns keys calls = some (.ok rows)) :
    rows.length = keys.length := by
  obtain ⟨_,_,_,same,_,rfl⟩ := successful_iff.mp h
  have n := congrArg List.length same
  simp only [List.length_map] at n
  simp [emit,n]

def map? (fn : Name) (src : Json) (columns : List OutputColumn) (keys : List Int) :
    Option Outcome := do
  let sigs ← (src.getObjValAs? (List Signature) "candidates").toOption
  let calls ← (src.getObjValAs? Observations "calls").toOption
  guard (src == Json.mkObj [("function",toJson fn),("candidates",toJson sigs),("calls",toJson calls)])
  let candidates ← sigs.mapM candidate?
  guard ((candidates.map Candidate.input).Nodup)
  project candidates columns keys calls

end SQLean.PLpgSQL.StreamTransfer
