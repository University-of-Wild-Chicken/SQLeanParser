import SQLean.PLpgSQL.TriggerTransfer

/-! Missing RETURN for data triggers without a supplied firing. The proof
uses the ordinary trigger machine, universally quantified over every
environment and incoming frame. It never constructs a table or a caller. -/
namespace SQLean.PLpgSQL.TriggerFallthrough
open Advanced TriggerTransfer
open Lean (Json toJson)

/-- These predicates have a boolean value at trigger entry without any
access to an OLD or NEW field. Both arms must have the same consequence. -/
inductive Test : Advanced.Expr → Prop where
  | found : Test (.column none "found" none)
  | operation : Test (.binary .eq (.column none "tg_op" none) (.literal (.text s)))
  | timing : Test (.binary .eq (.column none "tg_when" none) (.literal (.text s)))
  | level : Test (.binary .eq (.column none "tg_level" none) (.literal (.text s)))

def test? : (e : Advanced.Expr) → Option (PLift (Test e))
  | .column none "found" none => some ⟨.found⟩
  | .binary .eq (.column none "tg_op" none) (.literal (.text _)) => some ⟨.operation⟩
  | .binary .eq (.column none "tg_when" none) (.literal (.text _)) => some ⟨.timing⟩
  | .binary .eq (.column none "tg_level" none) (.literal (.text _)) => some ⟨.level⟩
  | _ => none

/-- Discharging the test never needs a specific branch choice. In
particular, the row-machine instance of TG_LEVEL can be replaced by
the statement outcome without changing the conclusion. -/
theorem Test.either (h : Test x) (e : Environment) (f : Frame) (yes no tail : PLProgram)
    (rest : List PLProgram) :
    ∃ b : Bool, step e ⟨f,.branch x yes no tail :: rest⟩ =
      some (.advance ⟨f,(if b then yes else no) :: tail :: rest⟩) := by
  cases h with
  | found =>
    exact ⟨some f.found == some true,rfl⟩
  | @operation s =>
    exact ⟨some (e.site.operation.toUpper == s) == some true,rfl⟩
  | @timing s =>
    exact ⟨some (e.site.timing.toUpper == s) == some true,rfl⟩
  | @level s =>
    exact ⟨some ("ROW" == s) == some true,rfl⟩

/-- A silent prefix always consumes itself and leaves control at the
continuation. A literal guard needs only its selected arm. -/
inductive Silent : PLProgram → Prop where
  | done : Silent .done
  | skip (tail : Silent next) : Silent (.skip next)
  | yes (arm : Silent a) (tail : Silent next) :
      Silent (.branch (.literal (.bool true)) a b next)
  | no (arm : Silent b) (tail : Silent next) :
      Silent (.branch (.literal (.bool false)) a b next)
  | both (test : Test x) (left : Silent a) (right : Silent b) (tail : Silent next) :
      Silent (.branch x a b next)

def silent? : (p : PLProgram) → Option (PLift (Silent p))
  | .done => some ⟨.done⟩
  | .skip p => do return ⟨.skip (← silent? p).down⟩
  | .branch (.literal (.bool true)) a _ tail => do
    return ⟨.yes (← silent? a).down (← silent? tail).down⟩
  | .branch (.literal (.bool false)) _ b tail => do
    return ⟨.no (← silent? b).down (← silent? tail).down⟩
  | .branch x a b tail => do
    return ⟨.both (← test? x).down (← silent? a).down (← silent? b).down (← silent? tail).down⟩
  | _ => none

/-- Check a path with arbitrary metadata observations, including
TG_LEVEL at statement entry. This evaluator consults no row image.
Only total tests from the fragment above may be observed. -/
def completes (observe : Advanced.Expr → Bool) : PLProgram → Bool
  | .done => true
  | .skip next => completes observe next
  | .branch x yes no next =>
    let arm := match x with
      | .literal (.bool b) => if b then completes observe yes else completes observe no
      | _ => (test? x).isSome &&
        (if observe x then completes observe yes else completes observe no)
    arm && completes observe next
  | _ => false

theorem Silent.all_observations (h : Silent p) (observe : Advanced.Expr → Bool) :
    completes observe p = true := by
  induction h with
  | done => rfl
  | skip _ ih => exact ih
  | yes _ _ arm tail | no _ _ arm tail => simp [completes,arm,tail]
  | both test _ _ _ left right tail =>
    cases test <;> simp [completes,test?,left,right,tail]

theorem Silent.detected (h : Silent p) : (silent? p).isSome = true := by
  induction h with
  | done => rfl
  | skip _ ih =>
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp ih
    simp [silent?,e]
  | yes _ _ arm tail | no _ _ arm tail =>
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp arm
    obtain ⟨b,g⟩ := Option.isSome_iff_exists.mp tail
    simp [silent?,e,g]
  | both test _ _ _ left right tail =>
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨b,g⟩ := Option.isSome_iff_exists.mp right
    obtain ⟨c,j⟩ := Option.isSome_iff_exists.mp tail
    cases test <;> simp [silent?,test?,e,g,j]


theorem Silent.falls (h : Silent p) : FallsThrough p := by
  induction h with
  | done => exact .done
  | skip _ ih => exact .skip ih
  | yes _ _ arm tail => exact .branchYes arm (.normal tail)
  | no _ _ arm tail => exact .branchNo arm (.normal tail)
  | both _ _ _ _ left _ tail => exact .branchYes left (.normal tail)

theorem Silent.resume (h : Silent p) (ran : Runs e ⟨f,rest⟩ answer) :
    Runs e ⟨f,p::rest⟩ answer := by
  induction h generalizing rest with
  | done => exact .advance rfl ran
  | skip _ ih => exact .advance rfl (ih ran)
  | yes _ _ arm tail | no _ _ arm tail => exact .advance rfl (arm (tail ran))
  | @both x a b next test _ _ _ left right tail =>
    obtain ⟨choice,eq⟩ := test.either e f a b next rest
    apply Runs.advance eq
    split
    · exact left (tail ran)
    · exact right (tail ran)

/-- Total execution as well as exclusion of any other outcome. No
change to either record, the relation, or accumulated messages. -/
theorem Silent.exact (h : Silent p) :
    Runs e ⟨f,[p]⟩ answer ↔ answer = ⟨f,.failed "2F005"⟩ := by
  have run := h.resume (fallthrough e f)
  exact ⟨fun other => deterministic other run,fun eq => eq.symm ▸ run⟩

structure Certificate (r : Routine) where
  program : TriggerTransfer.Open r
  scalar : ∃ t, r.result = .scalar t
  silent : Silent program.block

def certify (r : Routine) : Option (Certificate r) := do
  let program ← TriggerTransfer.certify r
  match h : r.result with
  | .scalar t => return ⟨program,⟨t,h⟩,(← silent? program.block).down⟩
  | _ => none

theorem Certificate.nonreturn (c : Certificate r) : alwaysReturns c.program.block = false :=
  c.silent.falls.noReturn

theorem Certificate.agrees (c : Certificate r) (siteProof : TriggerTransfer.Certificate catalog r site j) :
    siteProof.outcome = ⟨siteProof.initial,.failed "2F005"⟩ := by
  have same := RoutineBody.plpgsql.inj (siteProof.program.source.symm.trans c.program.source)
  have path := siteProof.path
  rw [same] at path
  exact c.silent.exact.mp path

def Certificate.report (c : Certificate r) : Json :=
  Json.mkObj [("stage","trigger-firing"),("scope","every-entry"),("sqlstate","2F005"),
    ("control",toJson c.program.operations),("frameUnchanged",toJson true)]

def conditions : List String := [
  "Every entry to this data-trigger body under stock PL/pgSQL runs to the end without a RETURN. The result is independent of trigger arguments, row images, timing and event.",
  "This body judgment does not assert successful registration, a triggering statement or an actual firing. Assume ordinary built-in operations and sufficient resources."]

end SQLean.PLpgSQL.TriggerFallthrough
