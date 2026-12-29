import SQLean.PLpgSQL.Conditions

namespace SQLean.PLpgSQL
open Advanced

inductive Outcome where
  | normal
  | returned
  | raised
  | jump (continuing : Bool) (target : Option Name)
  deriving Repr, DecidableEq

/-- Normal completion and CONTINUE repeat the current loop. EXIT leaves the
nearest matching loop. A labeled transfer to an outer loop propagates. -/
def leaveLoop? (label : Option Name) : Outcome → Option Outcome
  | .normal => none
  | .returned => some .returned
  | .raised => some .raised
  | jump@(.jump continuing target) =>
    if target.isNone || target == label then
      if continuing then none else some .normal
    else some jump

/-- An explicitly labeled EXIT can leave a BEGIN block. Unlabeled EXIT
and every CONTINUE pass through to an enclosing loop. -/
def leaveBlock (label : Name) : Outcome → Outcome
  | out@(.jump false (some target)) => if target == label then .normal else out
  | out => out

private def serial (first after : List Outcome) : List Outcome :=
  (first.flatMap (fun o => if o = .normal then after else [o])).eraseDups

/- Possible completions over all choices of conditions. Back edges cannot
introduce a new kind of finite completion beyond one possible body iteration.
A WHILE condition may skip the body on any test. -/
mutual
  def outcomes : PLProgram → List Outcome
    | .rejectedForQuery .. => []
    | .done => [.normal]
    | .configured _ body => outcomes body
    | .returnIntoRelation .. | .rethrow _ => [.raised]
    | .handled _ body handlers next => serial (outcomes body ++ handlerOutcomes handlers) (outcomes next)
    | .raiseStructured level _ _ next | .raiseMessage level _ _ next => if level = .exception then [.raised] else outcomes next
    | .returnSource .. | .returnVoid _ | .returnValue .. => [.returned]
    | .qualifiedInto _ _ _ next | .qualifiedDiagnostics _ _ next
    | .fieldInto _ _ _ next | .installRoutine _ _ next | .sqlStatement _ next | .routineComment _ next | .positioned _ _ next | .writeTree _ _ next | .mutationRows _ _ next | .mutation _ _ next | .returnNextOutputs next | .executeSQL _ _ _ next | .assignQuery _ _ _ next | .assignPath _ _ next | .assignSubscript _ _ _ _ next | .assignField _ _ _ next | .qualifiedCursor _ _ _ next | .cursorAction _ _ next | .diagnosticFields _ _ next | .diagnostics _ _ next | .returnNext _ next | .intoRows _ _ _ next | .returnRows _ next | .returnQuery _ _ next | .skip next | .performRows _ next | .perform _ next | .selectInto _ _ _ _ next | .assertion _ _ next | .assign _ _ next => outcomes next
    | .openRows _ _ _ next | .openQuery _ _ _ next | .openExecute _ _ _ _ next | .procedureCall _ next | .transaction _ _ next => outcomes next
    | .anonymous body next => serial ((outcomes body).map fun o => if o = .returned then .normal else o) (outcomes next)
    | .caseStmt _ arms next => serial (caseOutcomes arms) (outcomes next)
    | .branchQuery _ yes no next | .branch _ yes no next => serial (outcomes yes ++ outcomes no) (outcomes next)
    | .namedBlock label _ body next => serial ((outcomes body).map (leaveBlock label)) (outcomes next)
    | .block body next | .declared _ body next => serial (outcomes body) (outcomes next)
    | .transfer kind target guard next =>
      if guard.isSome then (.jump kind target :: outcomes next).eraseDups else [.jump kind target]
    | .forQualifiedCursor label _ _ _ body next _ | .forQualifiedRows label _ _ body next
    | .forQualifiedEach label _ _ _ body next
    | .forExecute label _ _ _ body next | .forCursor label _ _ body next _ | .forExplain label _ _ _ body next | .forEachTargets label _ _ _ body next | .forRows label _ _ body next | .forQuery label _ _ body next | .forEach label _ _ _ body next _ | .forRange label _ _ _ _ _ body next =>
      serial (.normal :: (outcomes body).filterMap (leaveLoop? label)) (outcomes next)
    | .loopStmt label test body next =>
      let exits := (outcomes body).filterMap (leaveLoop? label)
      serial ((if test.isSome then [.normal] else []) ++ exits) (outcomes next)

  def caseOutcomes : PLCaseArms → List Outcome
    | .whenArm _ body rest => outcomes body ++ caseOutcomes rest
    | .elseArm body => outcomes body
    | .missing => [.raised]

  def handlerOutcomes : PLHandlers → List Outcome
    | .last _ action => outcomes action
    | .more _ action rest => outcomes action ++ handlerOutcomes rest
end

def caseActions : PLCaseArms → List PLProgram
  | .whenArm _ body rest => body :: caseActions rest
  | .elseArm body => [body]
  | .missing => []

def missingElse : PLCaseArms → Bool
  | .whenArm _ _ rest => missingElse rest
  | .elseArm _ => false
  | .missing => true

private theorem caseMember {action : PLProgram} (a : PLCaseArms)
    (h : action ∈ caseActions a) (path : o ∈ outcomes action) : o ∈ caseOutcomes a := by
  cases a with
  | missing => simp [caseActions] at h
  | elseArm b => simp [caseActions] at h; simpa [h,caseOutcomes] using path
  | whenArm terms b rest =>
    rcases List.mem_cons.mp h with eq | tail
    · exact List.mem_append_left _ (eq ▸ path)
    · exact List.mem_append_right _ (caseMember rest tail path)

private theorem caseMisses (a : PLCaseArms) (h : missingElse a = true) : .raised ∈ caseOutcomes a := by
  cases a with
  | missing => simp [caseOutcomes]
  | elseArm b => simp [missingElse] at h
  | whenArm terms b rest => exact List.mem_append_right _ (caseMisses rest h)

private theorem Selects.mem (choice : Selects state handlers action) (path : o ∈ outcomes action) :
    o ∈ handlerOutcomes handlers := by
  induction choice with
  | last => exact path
  | first => exact List.mem_append_left _ path
  | later _ _ ih => exact List.mem_append_right _ (ih path)

mutual
  /-- Finite structural control paths, with explicit propagation, exit and
  repeated iteration. The condition values are abstract choices. -/
  inductive Reaches : PLProgram → Outcome → Prop where
    | done : Reaches .done .normal
    | configured (inside : Reaches body o) : Reaches (.configured opts body) o
    | returnIntoRelation : Reaches (.returnIntoRelation t q next) .raised
    | rethrow : Reaches (.rethrow next) .raised
    | guarded (run : Reaches body mid) (rest : Continues mid next o) :
        Reaches (.handled ds body handlers next) o
    | caught (stateCode : validState state = true) (selected : Selects state handlers action)
        (run : Reaches action mid) (rest : Continues mid next o) : Reaches (.handled ds body handlers next) o
    | skip (rest : Reaches next o) : Reaches (.skip next) o
    | structuredError : Reaches (.raiseStructured .exception form options next) .raised
    | structuredLog (continues : level ≠ .exception) (rest : Reaches next o) :
        Reaches (.raiseStructured level form options next) o
    | raiseError : Reaches (.raiseMessage .exception msg args next) .raised
    | raiseLog (continues : level ≠ .exception) (rest : Reaches next o) :
        Reaches (.raiseMessage level msg args next) o
    | qualifiedInto (rest : Reaches next o) : Reaches (.qualifiedInto cmd s dest next) o
    | qualifiedDiagnostics (rest : Reaches next o) : Reaches (.qualifiedDiagnostics a entries next) o
    | fieldInto (rest : Reaches next o) : Reaches (.fieldInto cmd s dest next) o
    | installRoutine (rest : Reaches next o) : Reaches (.installRoutine h b next) o
    | sqlStatement (rest : Reaches next o) : Reaches (.sqlStatement c next) o
    | routineComment (rest : Reaches next o) : Reaches (.routineComment c next) o
    | mutationRows (rest : Reaches next o) : Reaches (.mutationRows tree dest next) o
    | writeTree (rest : Reaches next o) : Reaches (.writeTree tree into next) o
    | positioned (rest : Reaches next o) : Reaches (.positioned write cursor next) o
    | mutation (rest : Reaches next o) : Reaches (.mutation cmd into next) o
    | executeSQL (rest : Reaches next o) : Reaches (.executeSQL cmd args dest next) o
    | qualifiedCursor (rest : Reaches next o) : Reaches (.qualifiedCursor l n a next) o
    | cursorAction (rest : Reaches next o) : Reaches (.cursorAction n a next) o
    | intoRows (rest : Reaches next o) : Reaches (.intoRows q strict targets next) o
    | returnRows (rest : Reaches next o) : Reaches (.returnRows q next) o
    | selectInto (rest : Reaches next o) : Reaches (.selectInto values strict targets predicate next) o
    | performRows (rest : Reaches next o) : Reaches (.performRows q next) o
    | perform (rest : Reaches next o) : Reaches (.perform e next) o
    | assertion (rest : Reaches next o) : Reaches (.assertion e msg next) o
    | assignQuery (rest : Reaches next o) : Reaches (.assignQuery n f q next) o
    | pathAssignment (rest : Reaches next o) : Reaches (.assignPath t e next) o
    | subscript (rest : Reaches next o) : Reaches (.assignSubscript n f indices e next) o
    | field (rest : Reaches next o) : Reaches (.assignField n f e next) o
    | assign (rest : Reaches next o) : Reaches (.assign name e next) o
    | diagnosticFields (rest : Reaches next o) : Reaches (.diagnosticFields a entries next) o
    | diagnostics (rest : Reaches next o) : Reaches (.diagnostics a entries next) o
    | returnNextOutputs (rest : Reaches next o) : Reaches (.returnNextOutputs next) o
    | returnNext (rest : Reaches next o) : Reaches (.returnNext e next) o
    | returnQuery (rest : Reaches next o) : Reaches (.returnQuery e filterExpr next) o
    | returnVoid : Reaches (.returnVoid next) .returned
    | returnSource : Reaches (.returnSource q next) .returned
    | returnValue : Reaches (.returnValue e next) .returned
    | openRows (rest : Reaches next o) : Reaches (.openRows n scroll source next) o
    | openQuery (rest : Reaches next o) : Reaches (.openQuery n scroll q next) o
    | openExecute (rest : Reaches next o) : Reaches (.openExecute n scroll cmd args next) o
    | procedureCall (rest : Reaches next o) : Reaches (.procedureCall cmd next) o
    | anonymous (run : Reaches body mid) (rest : Continues (if mid = .returned then .normal else mid) next o) :
        Reaches (.anonymous body next) o
    | transaction (rest : Reaches next o) : Reaches (.transaction commit chain next) o
    | caseMatch (choice : a ∈ caseActions arms) (run : Reaches a mid) (rest : Continues mid next o) :
        Reaches (.caseStmt subject arms next) o
    | caseMiss (missing : missingElse arms = true) : Reaches (.caseStmt subject arms next) .raised
    | branchQueryYes (arm : Reaches yes mid) (rest : Continues mid next o) : Reaches (.branchQuery q yes no next) o
    | branchQueryNo (arm : Reaches no mid) (rest : Continues mid next o) : Reaches (.branchQuery q yes no next) o
    | branchYes (arm : Reaches yes mid) (rest : Continues mid next o) : Reaches (.branch e yes no next) o
    | branchNo (arm : Reaches no mid) (rest : Continues mid next o) : Reaches (.branch e yes no next) o
    | namedBlock (inside : Reaches body mid) (rest : Continues (leaveBlock label mid) next o) : Reaches (.namedBlock label ds body next) o
    | block (inside : Reaches body mid) (rest : Continues mid next o) : Reaches (.block body next) o
    | declared (inside : Reaches body mid) (rest : Continues mid next o) : Reaches (.declared ds body next) o
    | jump : Reaches (.transfer kind target test next) (.jump kind target)
    | skipJump (rest : Reaches next o) : Reaches (.transfer kind target (some e) next) o
    | cursorDone (rest : Reaches next o) : Reaches (.forCursor label n c body next actuals) o
    | cursorLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forCursor label n c body next actuals) o
    | cursorAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forCursor label n c body next actuals) o) : Reaches (.forCursor label n c body next actuals) o
    | qualifiedCursorDone (rest : Reaches next o) : Reaches (.forQualifiedCursor label n blockName c body next actuals) o
    | qualifiedCursorLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forQualifiedCursor label n blockName c body next actuals) o
    | qualifiedCursorAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forQualifiedCursor label n blockName c body next actuals) o) : Reaches (.forQualifiedCursor label n blockName c body next actuals) o
    | execDone (rest : Reaches next o) : Reaches (.forExecute label targets cmd args body next) o
    | execLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forExecute label targets cmd args body next) o
    | execAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forExecute label targets cmd args body next) o) : Reaches (.forExecute label targets cmd args body next) o
    | planDone (rest : Reaches next o) : Reaches (.forExplain label targets opts q body next) o
    | planLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forExplain label targets opts q body next) o
    | planAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forExplain label targets opts q body next) o) : Reaches (.forExplain label targets opts q body next) o
    | rowsDone (rest : Reaches next o) : Reaches (.forRows label targets source body next) o
    | rowsLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forRows label targets source body next) o
    | rowsAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forRows label targets source body next) o) : Reaches (.forRows label targets source body next) o
    | qualifiedRowsDone (rest : Reaches next o) : Reaches (.forQualifiedRows label targets source body next) o
    | qualifiedRowsLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forQualifiedRows label targets source body next) o
    | qualifiedRowsAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forQualifiedRows label targets source body next) o) : Reaches (.forQualifiedRows label targets source body next) o
    | arrayTargetsDone (rest : Reaches next o) : Reaches (.forEachTargets label targets slice array body next) o
    | arrayTargetsLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forEachTargets label targets slice array body next) o
    | arrayTargetsAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forEachTargets label targets slice array body next) o) : Reaches (.forEachTargets label targets slice array body next) o
    | qualifiedEachDone (rest : Reaches next o) : Reaches (.forQualifiedEach label targets slice array body next) o
    | qualifiedEachLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forQualifiedEach label targets slice array body next) o
    | qualifiedEachAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forQualifiedEach label targets slice array body next) o) : Reaches (.forQualifiedEach label targets slice array body next) o
    | queryDone (rest : Reaches next o) : Reaches (.forQuery label targets q body next) o
    | queryLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forQuery label targets q body next) o
    | queryAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forQuery label targets q body next) o) : Reaches (.forQuery label targets q body next) o
    | eachDone (rest : Reaches next o) : Reaches (.forEach label name slice array body next remaining) o
    | eachLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forEach label name slice array body next remaining) o
    | eachAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forEach label name slice array body next remaining) o) : Reaches (.forEach label name slice array body next remaining) o
    | rangeDone (rest : Reaches next o) : Reaches (.forRange label n rev lo hi step body next) o
    | rangeLeave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.forRange label n rev lo hi step body next) o
    | rangeAgain (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.forRange label n rev lo hi step body next) o) :
        Reaches (.forRange label n rev lo hi step body next) o
    | whileDone (rest : Reaches next o) : Reaches (.loopStmt label (some e) body next) o
    | leave (inside : Reaches body mid) (routing : leaveLoop? label mid = some after)
        (rest : Continues after next o) : Reaches (.loopStmt label test body next) o
    | again (inside : Reaches body mid) (routing : leaveLoop? label mid = none)
        (later : Reaches (.loopStmt label test body next) o) : Reaches (.loopStmt label test body next) o

  inductive Continues : Outcome → PLProgram → Outcome → Prop where
    | normal (rest : Reaches next o) : Continues .normal next o
    | abrupt (transfer : o ≠ .normal) : Continues o next o
end

private theorem serialNormal {first after : List Outcome} {o : Outcome}
    (normal : .normal ∈ first) (rest : o ∈ after) : o ∈ serial first after :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨.normal, normal, by simpa using rest⟩)

theorem Reaches.mem {body : PLProgram} {o : Outcome} (p : Reaches body o) : o ∈ outcomes body := by
  induction p using Reaches.rec
    (motive_2 := fun mid next o _ => ∀ {first : List Outcome}, mid ∈ first → o ∈ serial first (outcomes next)) with
  | done | returnVoid | returnSource | returnValue | raiseError | structuredError | returnIntoRelation | rethrow => simp [outcomes]
  | raiseLog continues _ rest | structuredLog continues _ rest => simpa [outcomes, continues] using rest
  | qualifiedInto _ rest | qualifiedDiagnostics _ rest
  | fieldInto _ rest | installRoutine _ rest | sqlStatement _ rest | routineComment _ rest | positioned _ rest | writeTree _ rest | mutationRows _ rest | mutation _ rest | returnNextOutputs _ rest | executeSQL _ rest | assignQuery _ rest | pathAssignment _ rest | subscript _ rest | field _ rest | qualifiedCursor _ rest | cursorAction _ rest | returnRows _ rest | intoRows _ rest | diagnosticFields _ rest | diagnostics _ rest | returnNext _ rest | returnQuery _ rest | skip _ rest | performRows _ rest | perform _ rest | selectInto _ rest | assertion _ rest | assign _ rest => exact rest
  | guarded _ _ inside tail => exact tail (List.mem_append_left _ inside)
  | caught _ selected _ _ inside tail => exact tail (List.mem_append_right _ (selected.mem inside))
  | configured _ inside => exact inside
  | openRows _ rest | openQuery _ rest | openExecute _ rest | procedureCall _ rest | transaction _ rest => exact rest
  | namedBlock _ _ inside rest | anonymous _ _ inside rest => exact rest (List.mem_map.mpr ⟨_,inside,rfl⟩)
  | caseMatch choice _ _ path rest => exact rest (caseMember _ choice path)
  | caseMiss missing =>
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨.raised,caseMisses _ missing,by simp⟩)
  | branchYes _ _ arm tail | branchQueryYes _ _ arm tail => exact tail (List.mem_append_left _ arm)
  | branchNo _ _ arm tail | branchQueryNo _ _ arm tail => exact tail (List.mem_append_right _ arm)
  | block _ _ inside tail | declared _ _ inside tail => exact tail inside
  | jump => simp [outcomes]; split <;> simp
  | skipJump _ rest => simp [outcomes, rest]
  | execDone _ rest | cursorDone _ rest | qualifiedCursorDone _ rest | planDone _ rest | rowsDone _ rest | qualifiedRowsDone _ rest | arrayTargetsDone _ rest | qualifiedEachDone _ rest | queryDone _ rest | eachDone _ rest | rangeDone _ rest => exact serialNormal (by simp) rest
  | execLeave _ routing _ inside tail | cursorLeave _ routing _ inside tail | qualifiedCursorLeave _ routing _ inside tail | planLeave _ routing _ inside tail | rowsLeave _ routing _ inside tail | qualifiedRowsLeave _ routing _ inside tail | arrayTargetsLeave _ routing _ inside tail | qualifiedEachLeave _ routing _ inside tail | queryLeave _ routing _ inside tail | eachLeave _ routing _ inside tail | rangeLeave _ routing _ inside tail =>
    exact tail (List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, inside, routing⟩))
  | execAgain _ _ _ _ later | cursorAgain _ _ _ _ later | qualifiedCursorAgain _ _ _ _ later | planAgain _ _ _ _ later | rowsAgain _ _ _ _ later | qualifiedRowsAgain _ _ _ _ later | arrayTargetsAgain _ _ _ _ later | qualifiedEachAgain _ _ _ _ later | queryAgain _ _ _ _ later | eachAgain _ _ _ _ later | rangeAgain _ _ _ _ later => exact later
  | whileDone _ rest => exact serialNormal (by simp) rest
  | leave _ routing _ inside tail =>
    exact tail (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, inside, routing⟩))
  | again _ _ _ _ later => exact later
  | normal _ rest present => exact serialNormal present rest
  | abrupt transfer present =>
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, present, by simp [transfer]⟩)

abbrev FallsThrough (body : PLProgram) := Reaches body .normal

def alwaysReturns (body : PLProgram) : Bool :=
  let completions := outcomes body
  (completions.contains .returned || completions.contains .raised) && !completions.contains .normal

theorem FallsThrough.noReturn {body : PLProgram} (path : FallsThrough body) : alwaysReturns body = false := by
  simp [alwaysReturns, path.mem]

end SQLean.PLpgSQL
