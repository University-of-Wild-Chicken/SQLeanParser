import SQLean.RoutineContract.DeclaredRange
import SQLean.RoutineContract.RangePredicates

/-! Project one function range after resolving its actual
arguments, aliases and ordinality. Name errors in the SELECT list
precede any body execution or transfer of an OUT row. -/
namespace SQLean.RoutineContract.RangeProjection
open Advanced SelectContract NamedArguments DeclaredRange
open Lean (Json toJson)

/-- Expand a whole wildcard, or derive the typed expression before
applying its output label. All targets use the same input namespace. -/
inductive Item (s : Source) : Advanced.SelectItem → List OutputColumn → Prop where
  | star (visible : wildcardBound s.namespace_ qual none = true) :
      Item s (.all qual) (s.namespace_.starColumns qual)
  | value (parsed : projected? e = some term) (typed : Typed s term.term c) :
      Item s (.expression e label) [term.column c label]

theorem Item.unique (p : Item s item a) (q : Item s item b) : a = b := by
  cases p with
  | star => cases q; rfl
  | value hp x =>
    cases q with
    | value hq y =>
      cases Option.some.inj (hp.symm.trans hq)
      rw [x.unique y]

inductive Missing (s : Source) : Advanced.SelectItem → String → Prop where
  | star (absent : s.namespace_.matchingRelations n = []) : Missing s (.all (some n)) "42P01"
  | value (parsed : projected? e = some term) (bad : Failed s term.term code) :
      Missing s (.expression e label) code

theorem Missing.excludes (m : Missing s item code) : ¬ Item s item output := by
  intro ok
  cases m with
  | star absent =>
    cases ok with
    | star h => simp [wildcardBound,absent] at h
  | value hp bad =>
    cases ok with
    | value hq y =>
      cases Option.some.inj (hp.symm.trans hq)
      exact bad.excludes y

theorem Missing.unique (m : Missing s item code) (n : Missing s item other) : code = other := by
  cases m with
  | star => cases n; rfl
  | value hp bad =>
    cases n with
    | value hq y =>
      cases Option.some.inj (hp.symm.trans hq)
      exact bad.unique y

inductive Pick (s : Source) (item : Advanced.SelectItem) where
  | yes (cols : List OutputColumn) (proof : Item s item cols)
  | no (code : String) (proof : Missing s item code)

private def pick? (s : Source) :
    (item : Advanced.SelectItem) → Option (Pick s item)
  | .all none none => do
    if star : wildcardBound s.namespace_ none none then return .yes _ (.star star)
    none
  | .all (some n) none => do
    if star : wildcardBound s.namespace_ (some n) none then return .yes _ (.star star)
    if h : s.namespace_.matchingRelations n = [] then return .no _ (.star h)
    none
  | .expression e _ => do
    match parsed : projected? e with
    | none => none
    | some term =>
      match ← infer? s term.term with
      | .yes _ h => return .yes _ (.value parsed h)
      | .no _ h => return .no _ (.value parsed h)
  | _ => none

inductive Projects (s : Source) : List Advanced.SelectItem → List OutputColumn → Prop where
  | nil : Projects s [] []
  | cons (first : Item s x head) (rest : Projects s xs tail) :
      Projects s (x :: xs) (head ++ tail)

theorem Projects.unique (x : Projects s items a) (y : Projects s items b) : a = b := by
  induction x generalizing b with
  | nil => cases y; rfl
  | cons f _ ih =>
    cases y with
    | cons g rest => rw [f.unique g,ih rest]

inductive Refutation (s : Source) : List Advanced.SelectItem → Nat → String → Prop where
  | here (h : Missing s x code) : Refutation s (x :: xs) 0 code
  | later (h : Item s x cols) (tail : Refutation s xs i code) :
      Refutation s (x :: xs) (i+1) code

theorem Refutation.excludes (r : Refutation s items i code) :
    ¬ Projects s items cols := by
  intro p
  induction r generalizing cols with
  | here h => cases p with | cons hs _ => exact h.excludes hs
  | later _ _ ih => cases p with | cons _ ht => exact ih ht

theorem Refutation.inBounds (r : Refutation s items i code) :
    i < items.length := by
  induction r with
  | here => simp
  | later _ _ ih => simpa using ih

theorem Refutation.first (p : Refutation s items i code) (q : Refutation s items k other) :
    i = k := by
  induction p generalizing k with
  | here h =>
    cases q with
    | here => rfl
    | later ok _ => exact False.elim (h.excludes ok)
  | later ok _ ih =>
    cases q with
    | here h => exact False.elim (h.excludes ok)
    | later _ tail => rw [ih tail]

/-- Target order and nested operand order determine the SQLSTATE. -/
theorem Refutation.diagnostic (p : Refutation s items i code) (q : Refutation s items k other) :
    code = other := by
  induction p generalizing k with
  | here h =>
    cases q with
    | here fail => exact h.unique fail
    | later ok _ => exact False.elim (h.excludes ok)
  | later ok _ ih =>
    cases q with
    | here h => exact False.elim (h.excludes ok)
    | later _ tail => exact ih tail

inductive Decision (s : Source) (items : List Advanced.SelectItem) where
  | bound (cols : List OutputColumn) (proof : Projects s items cols)
  | failed (pos : Nat) (code : String) (denied : Refutation s items pos code)

def decide? (s : Source) : (items : List Advanced.SelectItem) → Option (Decision s items)
  | [] => some (.bound [] .nil)
  | item :: rest => do
    match ← pick? s item with
    | .no code denied => return .failed 0 code (.here denied)
    | .yes first ok =>
      match ← decide? s rest with
      | .failed pos code denied => return .failed (pos+1) code (.later ok denied)
      | .bound tail proof => return .bound (first ++ tail) (.cons ok proof)

variable {r : Routine} {source : String} {call : Call r source}
  {d : NamedArguments.Decision call} {q : Request d}

/-- A failure resolving the function or its descriptor takes priority
over checking the caller's targets. Later transfer errors do not. -/
def visible? : Outcome q → Option Source
  | .matched _ _ desc _ | .mismatch _ _ desc _ | .aborted _ _ desc .. => some ⟨desc.visible,false⟩
  | _ => none

def recordVisible? (c : RecordCall.Checked d) : Option Source :=
  match c.result with
  | .accepted desc => some ⟨desc.visible,true⟩
  | .refused .. => none

def targets? (stmt : Advanced.Statement) : Option (List Advanced.SelectItem) := do
  let query ← rangeQuery? stmt
  let .select select := query.body | none
  -- Predicates, grouping, sorting and pagination must see the same resolved range even under a plain SELECT *.
  guard (select.items != [.all] || select.whereClause.isSome || select.distinct ||
    !select.distinctOn.isEmpty || !select.groupBy.isEmpty || select.having.isSome ||
    !query.orderBy.isEmpty || query.limit.isSome || query.offset.isSome)
  return select.items

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  scope : Source
  seen : visible = some scope
  items : List Advanced.SelectItem
  written : targets? tree = some items
  result : Decision scope items

def project? (tree : Advanced.Statement) (visible : Option Source) :
    Option (Certificate tree visible) := do
  match seen : visible, written : targets? tree with
  | some s, some items => return ⟨s,seen,items,written,← decide? s items⟩
  | _, _ => none

def Certificate.issue (p : Certificate tree visible) : Option Diagnostic :=
  match p.result with
  | .failed _ code _ => some ⟨"postgresql." ++ code,if code == "42804" then
        "A function range predicate requires a Boolean input" else "Unresolved function range projection"⟩
  | .bound cols _ =>
    if cols.length > 1664 then some ⟨"postgresql.54011","Too many projected columns"⟩ else none

/-- For a completed range binding, success is equivalent to the
existence of an ordered projection within PostgreSQL's column limit.
The bound counts expanded fields, including every repeated wildcard. -/
theorem Certificate.correct (p : Certificate tree visible) :
    p.issue = none ↔ ∃ cols, Projects p.scope p.items cols ∧ cols.length ≤ 1664 := by
  unfold issue
  cases p.result with
  | failed i code h =>
    constructor
    · intro bad; contradiction
    · rintro ⟨_,ok,_⟩; exact False.elim (h.excludes ok)
  | bound cols h =>
    dsimp only
    constructor
    · intro good
      refine ⟨cols,h,?_⟩
      split at good <;> first | contradiction | omega
    · rintro ⟨other,ok,width⟩
      rw [h.unique ok,ite_eq_right (Nat.not_lt.mpr width)]

private def column (c : OutputColumn) : Json :=
  let t := if c.type.base == .catalogAtom .anonymousRecord then "record"
    else UnknownArguments.label c.type.base.unmodified
  Json.mkObj [("name",toJson c.name),("type",toJson t),("nullable",toJson c.type.nullable)]

def Certificate.report (p : Certificate tree visible) : Json :=
  match p.result with
  | .bound cols _ =>
    if cols.length > 1664 then
      Json.mkObj [("columnCount",toJson cols.length),("sqlstate",toJson "54011")]
    else Json.mkObj [("columns",toJson (cols.map column))]
  | .failed i code _ => Json.mkObj [("targetIndex",toJson i),("sqlstate",toJson code),
      ("visibleColumns",toJson (p.scope.namespace_.output.map column))]

end SQLean.RoutineContract.RangeProjection
