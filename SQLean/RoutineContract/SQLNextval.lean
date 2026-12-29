import SQLean.RoutineContract.SQLInputs
import SQLean.CallContract.Json

/-! SQL defaults and RETURN expressions can pass an untyped string to
nextval. An application overload with a string input can win before
the regclass input function would run. No relation is needed then. -/
namespace SQLean.RoutineContract.SQLNextval
open Advanced SelectContract
open Lean (Json toJson)

/-- All candidates here have exactly one IN argument. An absent scalar
result denotes a procedure, which still participates in lookup. -/
structure Candidate where
  schema : Name
  inputOid : Nat
  result : Option ScalarType
  deriving Repr, BEq

/-- Stock scalar input identities in the supported candidate set. -/
private def inputOid? : ScalarType → Option Nat
  | .text => some 25
  | .varchar _ => some 1043
  | .smallInt => some 21
  | .int32 => some 23
  | .int64 => some 20
  | .numeric _ => some 1700
  | .real => some 700
  | .doublePrecision => some 701
  | .bool => some 16
  | _ => none

private def candidate? (r : Routine) : Option Candidate := do
  let ns ← r.schema
  guard (r.defaults.isEmpty && r.arguments.all (·.mode == .input))
  let [input] := CallContract.signature r | none
  let oid ← inputOid? input
  match r.result with
  | .scalar ty => return ⟨ns,oid,some (← routineType ty)⟩
  | .procedure => return ⟨ns,oid,none⟩
  | _ => none

/-- A second, OID-based installation inventory, when supplied, must
agree on every visible signature including pg_catalog.nextval(regclass).
It need not supply pg_class, because no regclass literal will be bound. -/
private def agrees (path : List Name) (rows : List Candidate) (s : LanguageRoutineContract.State) : Bool :=
  let expected : List LanguageRoutineContract.Identity :=
    ⟨"pg_catalog","nextval",[2205]⟩ :: rows.map (fun c => ⟨c.schema,"nextval",[c.inputOid]⟩)
  let actual := s.existing.filter (fun c => c.name == "nextval" && s.searchPath.contains c.schema)
  LanguageRoutineContract.legal s && s.checkFunctionBodies && !s.registerSql &&
    s.searchPath == "pg_catalog" :: path && s.temporarySchema.isNone &&
    s.closedRoutines.contains "nextval" && actual.length == expected.length &&
    expected.all actual.contains && !s.types.any (fun t => t.name == "nextval" && s.searchPath.contains t.schema)

structure Inventory where
  path : List Name
  ordered : List Candidate

private def inventory? (schema : String) : Option Inventory := do
  let doc ← (Json.parse schema >>= Json.getObj?).toOption
  guard (doc.toList.all fun (k,v) => ["tables","routineRegistry","languageRoutineState"].contains k ||
    (k == "rawModeVariables" && v == Json.arr #[]))
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.wellFormed && reg.concrete && reg.searchPath.all (fun n =>
      !n.startsWith "pg_" && !["information_schema","$user"].contains n) &&
    reg.definitions.all (fun r => r.schema.any reg.searchPath.contains))
  let rows ← (reg.definitions.filter (·.name == "nextval")).mapM candidate?
  guard (!rows.isEmpty)
  let extra ← (LanguageRoutineContract.decode schema).toOption
  guard (extra.all (agrees reg.searchPath rows))
  return ⟨reg.searchPath,reg.searchPath.flatMap fun ns => rows.filter (·.schema == ns)⟩

/-- Identical input signatures are considered in namespace order. An
unknown string chooses the string category, with text preferred over
varchar. Without string candidates, stock regclass and a boolean
candidate have incompatible categories. Otherwise double precision
is the sole preferred numeric input. All other numeric arguments
tie with regclass. -/
def winner (rows : List Candidate) : Option Candidate :=
  rows.find? (·.inputOid == 25) <|> rows.find? (·.inputOid == 1043) <|>
    (if rows.any (·.inputOid == 16) then none else rows.find? (·.inputOid == 701))

def First (rows : List Candidate) (c : Candidate) (oid : Nat) : Prop :=
  c.inputOid = oid ∧ ∃ earlier later, rows = earlier ++ c :: later ∧
    ∀ r ∈ earlier, r.inputOid ≠ oid

private theorem firstOfFind {rows : List Candidate} {c : Candidate} {oid : Nat}
    (h : rows.find? (·.inputOid == oid) = some c) : First rows c oid := by
  simpa [First,List.find?_eq_some_iff_append] using h

theorem winner_first {rows : List Candidate} {c : Candidate} (h : winner rows = some c) :
    First rows c 25 ∨ ((∀ r ∈ rows, r.inputOid ≠ 25) ∧
      (First rows c 1043 ∨ ((∀ r ∈ rows, r.inputOid ≠ 1043) ∧
        (∀ r ∈ rows, r.inputOid ≠ 16) ∧ First rows c 701))) := by
  unfold winner at h
  cases e : rows.find? (·.inputOid == 25) with
  | some x =>
    left
    apply firstOfFind
    simpa [e] using h
  | none =>
    refine Or.inr ⟨by simpa [List.find?_eq_none] using e,?_⟩
    cases v : rows.find? (·.inputOid == 1043) with
    | some x =>
      left
      apply firstOfFind
      simpa [e,v] using h
    | none =>
      cases b : rows.any (·.inputOid == 16) with
      | true => simp [e,v,b] at h
      | false =>
        exact Or.inr ⟨by simpa [List.find?_eq_none] using v,
          by simpa using b,firstOfFind (by simpa [e,v,b] using h)⟩

theorem winner_none (rows : List Candidate) : winner rows = none ↔
    (∀ r ∈ rows, r.inputOid ≠ 25) ∧ (∀ r ∈ rows, r.inputOid ≠ 1043) ∧
    ((∃ r ∈ rows, r.inputOid = 16) ∨ ∀ r ∈ rows, r.inputOid ≠ 701) := by
  cases b : rows.any (·.inputOid == 16) with
  | true =>
    have t : ∃ r ∈ rows, r.inputOid = 16 := by simpa using b
    simp [winner,List.find?_eq_none,b,t]
  | false =>
    have t : ¬∃ r ∈ rows, r.inputOid = 16 := by simpa using b
    simp [winner,List.find?_eq_none,b,t]

private def coerce (c : Candidate) (literal : String) : LiteralInput.Outcome :=
  if c.inputOid == 701 then LiteralInput.classify .doublePrecision literal else .accepted

/-- A selected procedure is rejected before coercion of the literal.
A function call must pass the selected input routine before assignment. -/
inductive Decision (literal : String) (isDefault : Bool) : Option Candidate → Option String → Prop where
  | ambiguous : Decision literal isDefault none (some "42725")
  | procedure {c : Candidate} (kind : c.result = none) : Decision literal isDefault (some c) (some "42809")
  | badInput {c : Candidate} (kind : c.result = some ty) (fault : coerce c literal = .refused state) :
      Decision literal isDefault (some c) (some state)
  | scalar {c : Candidate} (kind : c.result = some ty) (input : coerce c literal = .accepted)
      (assignment : fieldAssignment? ty .int32 = some fits) :
      Decision literal isDefault (some c) (if fits then none else some (if isDefault then "42804" else "42P13"))

theorem decision_unique {literal isDefault selected a b}
    (left : Decision literal isDefault selected a)
    (right : Decision literal isDefault selected b) : a = b := by
  cases left <;> cases right <;> simp_all

structure Checked (r : Routine) (schema : String) where
  literal : Name
  isDefault : Bool
  source : SQLInputs.plan? r = some (.relation literal isDefault)
  inventory : Inventory
  supplied : inventory? schema = some inventory
  selected : Option Candidate
  binding : winner inventory.ordered = selected
  issue : Option String
  decision : Decision literal isDefault selected issue

theorem Checked.unique {r schema} (x y : Checked r schema) :
    x.selected = y.selected ∧ x.issue = y.issue := by
  have same : x.inventory = y.inventory := Option.some.inj (x.supplied.symm.trans y.supplied)
  have found := x.binding
  rw [same,y.binding] at found
  have origin := Option.some.inj (x.source.symm.trans y.source)
  have slots := SQLInputs.Plan.relation.inj origin
  have evidence := x.decision
  rw [slots.1,slots.2,← found] at evidence
  exact ⟨found.symm,decision_unique evidence y.decision⟩

def check? (r : Routine) (schema : String) : Option (Checked r schema) := do
  match source : SQLInputs.plan? r with
  | some (.relation name isDefault) =>
    guard (r.name != "nextval")
    match supplied : inventory? schema with
    | some inv =>
      match found : winner inv.ordered with
      | none => return ⟨name,isDefault,source,inv,supplied,_,found,_,.ambiguous⟩
      | some selected =>
        match kind : selected.result with
        | none => return ⟨name,isDefault,source,inv,supplied,_,found,_,.procedure kind⟩
        | some ty =>
          match input : coerce selected name with
          | .outside => none
          | .refused _ => return ⟨name,isDefault,source,inv,supplied,_,found,_,.badInput kind input⟩
          | .accepted =>
            match assignment : fieldAssignment? ty .int32 with
            | some _ => return ⟨name,isDefault,source,inv,supplied,_,found,_,.scalar kind input assignment⟩
            | none => none
    | none => none
  | _ => none

def Checked.detail {r schema} (cert : Checked r schema) : Json :=
  let selected := cert.selected
  Json.mkObj [("literal",toJson cert.literal),("default",toJson cert.isDefault),
    ("searchPath",toJson cert.inventory.path),("selectedSchema",toJson (selected.map (·.schema))),
    ("selectedInputOid",toJson (selected.map (·.inputOid)))]

def message : String → String
  | "42804" => "The selected nextval result cannot supply the parameter default"
  | "42P13" => "The selected nextval result cannot supply the declared RETURN type"
  | "42809" => "The selected nextval overload is a procedure"
  | "22P02" | "22003" => "The literal cannot supply the selected double precision parameter"
  | _ => "The unknown literal does not distinguish the competing nextval signatures"

def conditions := [
  "Stock pg_catalog.nextval(regclass) precedes the effective application path. The registry lists all competing routines. No type named nextval or additional casts take part in lookup.",
  "SQL body and parameter default binding only. The declared signatures, creation namespace and privileges are supplied. Callee execution and installation are external."]

end SQLean.RoutineContract.SQLNextval
