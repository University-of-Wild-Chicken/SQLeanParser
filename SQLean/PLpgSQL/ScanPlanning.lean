import SQLean.PLpgSQL.RowCalls

/-! For unordered and partial scans, certify the status common to every
allowed order and admitted argument. Include the rows or count when
those are also determined. Query order is always significant. -/
namespace SQLean.PLpgSQL.ScanPlanning
open Advanced SelectContract BodyTransfer ScanTransfer
open Lean (Json toJson)

private def pairwise (f : Json → Json → Bool) : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && pairwise f xs ys
  | _, _ => false

private theorem pairwise_sound {f : Json → Json → Bool} (same : ∀ x y, f x y = true → x = y)
    (xs ys) (compared : pairwise f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [pairwise,Bool.and_eq_true] at compared
      rw [same x y compared.1,ih ys compared.2]

/-- Compare only cells in the scan fragment, with at most six array axes.
A failed comparison is inconclusive. -/
def sameCell : Nat → Json → Json → Bool
  | _, .null, .null => true
  | _, .num a, .num b => decide (a = b)
  | _, .bool a, .bool b => a == b
  | _, .str a, .str b => a == b
  | n+1, .arr a, .arr b => pairwise (sameCell n) a.toList b.toList
  | _, _, _ => false

theorem sameCell_sound (depth) : ∀ x y, sameCell depth x y = true → x = y := by
  induction depth with
  | zero => intro x y; cases x <;> cases y <;> simp [sameCell]
  | succ n ih =>
    intro x y
    cases x <;> cases y <;> simp [sameCell]
    intro eq
    exact Array.toList_inj.mp (pairwise_sound ih _ _ eq)

def uniform : Rows → Bool
  | [] => true
  | row :: rest => rest.all (pairwise (sameCell 6) row)

theorem invariant (ok : uniform rows = true) (p : other.Perm rows) : other = rows := by
  cases rows with
  | nil => simpa using p
  | cons row rest =>
    have copies : row :: rest = List.replicate (row :: rest).length row := by
      apply List.eq_replicate_of_mem
      intro v member
      rcases List.mem_cons.mp member with rfl | h
      · rfl
      exact (pairwise_sound (sameCell_sound 6) _ _ (List.all_eq_true.mp ok _ h)).symm
    rw [copies] at p ⊢
    exact List.perm_replicate.mp p

inductive View where
  | bag (rows : Rows)
  | emptyOnly (empty : Bool)

def View.Allows (rows : Rows) : View → Prop
  | .bag known => rows.Perm known
  | .emptyOnly flag => rows.isEmpty = flag

def View.empty : View → Bool
  | .bag rows => rows.isEmpty
  | .emptyOnly flag => flag

theorem View.empty_exact {v : View} (h : v.Allows rows) : rows.isEmpty = v.empty := by
  cases v with
  | bag _ => exact List.Perm.isEmpty_eq h
  | emptyOnly _ => exact h

def View.project? (f : List Json → List Json) : View → Option Rows
  | .bag rows => if uniform (rows.map f) then some (rows.map f) else none
  | .emptyOnly true => some []
  | .emptyOnly false => none

theorem View.projected {v : View} (same : v.project? f = some out) (allowed : v.Allows rows) :
    rows.map f = out := by
  cases v with
  | bag known =>
    simp only [project?] at same
    split at same
    · cases same; exact invariant (by assumption) (List.Perm.map f allowed)
    · contradiction
  | emptyOnly b =>
    cases b with
    | false => contradiction
    | true =>
      cases rows with
      | nil => cases same; rfl
      | cons => contradiction

def conflict (p : Conflict) (cols : List OutputColumn) (v : View) : Option RowCalls.Outcome :=
  match resolve p cols with
  | .error e => some (.error e)
  | .ok plan =>
    if v.empty || rowResultAccepts (.named cols) plan.fields then
      (v.project? plan.emit).map Except.ok
    else some (.error "42804")

theorem conflict_sound (h : conflict p cols v = some result) (allowed : v.Allows rows) :
    evaluate p cols rows = result := by
  cases resolved : resolve p cols with
  | error state =>
    simp only [conflict,resolved,Option.some.injEq] at h
    exact (name_first resolved rows).trans h
  | ok plan =>
    simp only [conflict,resolved] at h
    simp only [evaluate,resolved,Except.bind,transfer,View.empty_exact allowed]
    split at h
    next good =>
      obtain ⟨out,same,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ite_eq_left good,View.projected same allowed]
    next bad => cases h; rw [ite_eq_right bad]

inductive Input where
  | known (value : Option Int)
  | unknown

def int4 (x : Int) := decide (-2147483648 ≤ x ∧ x < 2147483648)

def Input.Allows (key : Option Int) : Input → Prop
  | .known v => key = v
  | .unknown => key.all int4 = true

def cell (i : Nat) (row : List Json) := row[i]?.bind (·.getInt?.toOption)

/-- A NULL field or a bigint outside the int4 range cannot match any
admitted parameter. -/
def unreachable (i : Nat) (rows : Rows) :=
  rows.all (fun row => !(cell i row).any int4)

theorem no_match (h : unreachable i known = true) (p : rows.Perm known)
    (bounded : key.all int4 = true) : matching i key rows = [] := by
  cases key with
  | none => rfl
  | some n =>
    apply List.filter_eq_nil_iff.mpr
    intro a hit
    have no := List.all_eq_true.mp h a (p.mem_iff.mp hit)
    change int4 n = true at bounded
    change ¬(cell i a == some n) = true
    by_cases eq : cell i a = some n <;> simp_all

def selected? (i : Nat) (key : Input) : View → Option Rows
  | .emptyOnly flag => if flag || (key matches .known none) then some [] else none
  | .bag rows => match key with
    | .known value =>
      let hits := matching i value rows
      if uniform hits then some hits else none
    | .unknown => if unreachable i rows then some [] else none

theorem selected_sound (h : selected? i input v = some hits)
    (param : input.Allows key) (allowed : v.Allows rows) : matching i key rows = hits := by
  cases v with
  | emptyOnly b =>
    cases b with
    | true =>
      cases rows with
      | nil => cases h; cases key <;> rfl
      | cons => contradiction
    | false =>
      cases input with
      | unknown => contradiction
      | known x =>
        cases x with
        | none => cases h; rw [show key = none from param]; rfl
        | some => contradiction
  | bag known =>
    cases input with
    | known x =>
      change key = x at param
      subst x
      simp only [selected?] at h
      split at h
      · cases h
        apply invariant (by assumption)
        cases key with
        | none => exact List.Perm.refl []
        | some => exact List.Perm.filter _ allowed
      · contradiction
    | unknown =>
      simp only [selected?] at h
      split at h
      · cases h; exact no_match (known := known) (by assumption) allowed param
      · contradiction

/-- The only additional property of an unobserved table needed here
is the range of its smallint cells. -/
def NarrowFields (cols : List OutputColumn) (rows : Rows) : Prop :=
  ∀ name field i, find? cols name = some (field,i) → field.type.base = .smallInt →
    ∀ row ∈ rows, ∀ n, cell i row = some n → -32768 ≤ n ∧ n < 32768

theorem no_small_match (lookup : find? cols name = some (field,i))
    (narrow : field.type.base = .smallInt) (typedRows : NarrowFields cols rows)
    (outside : ¬ (-32768 ≤ n ∧ n < 32768)) : matching i (some n) rows = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro row hit
  simp only [beq_iff_eq]
  exact fun eq => outside (typedRows name field i lookup narrow row hit n eq)

def impossible (t : ScalarType) : Input → Bool
  | .known (some n) => decide (t = .smallInt ∧ ¬ (-32768 ≤ n ∧ n < 32768))
  | _ => false

def into (cols : List OutputColumn) (name : Name) (input : Input) (v : View) :
    Option RowCalls.Outcome := do
  let some (field,i) := find? cols name | return .error "42703"
  if noEquality field.type.base then return .error "42883"
  guard (integerKey field.type.base)
  let hits ← if impossible field.type.base input then some [] else selected? i input v
  return .ok (RowCalls.first cols.length hits)

theorem into_sound (h : into cols name input v = some result)
    (param : input.Allows key) (allowed : v.Allows rows) (typedRows : NarrowFields cols rows) :
    RowCalls.selectInto cols name key rows = some result := by
  cases lookup : find? cols name with
  | none => simpa [into,RowCalls.selectInto,lookup] using h
  | some pair =>
    obtain ⟨field,i⟩ := pair
    by_cases bad : noEquality field.type.base = true
    · simpa [into,RowCalls.selectInto,lookup,bad] using h
    simp [into,RowCalls.selectInto,lookup,bad,guard,Option.bind_eq_some_iff,Alternative.failure] at h ⊢
    obtain ⟨ok,choice⟩ := h
    refine ⟨ok,?_⟩
    split at choice
    next impossibleKey =>
      cases choice
      cases input with
      | unknown => contradiction
      | known x =>
        change key = x at param
        subst key
        cases x with
        | none => contradiction
        | some n =>
          simp only [impossible,decide_eq_true_eq] at impossibleKey
          rw [no_small_match lookup impossibleKey.1 typedRows impossibleKey.2]
    next =>
      obtain ⟨hits,same,resultEq⟩ := Option.bind_eq_some_iff.mp choice
      rw [selected_sound same param allowed]
      exact Option.some.inj resultEq

inductive Premise where
  | scan (v : View)
  | twice (first second : View)
  | project (p : Conflict) (v : View)
  | firstRow (name : Name) (input : Input) (v : View)

def Premise.decide? (cols : List OutputColumn) : Premise → Option RowCalls.Outcome
  | .scan v => (v.project? id).map Except.ok
  | .twice a b => do return .ok ((← a.project? id) ++ (← b.project? id))
  | .project p v => conflict p cols v
  | .firstRow name input v => into cols name input v

/-- Separate the return value from the validity of the invocation.
If the contents vary we may still be able to certify a row count. -/
inductive Decision where
  | fixed (outcome : RowCalls.Outcome)
  | success (count : Option Nat)

def Decision.Accepts (actual : RowCalls.Outcome) : Decision → Prop
  | .fixed out => actual = out
  | .success count => ∃ rows, actual = .ok rows ∧ ∀ n, count = some n → rows.length = n

def View.count : View → Option Nat
  | .bag rows => some rows.length
  | .emptyOnly flag => if flag then some 0 else none

theorem View.count_exact {v : View} (allowed : v.Allows rows) (h : v.count = some n) :
    rows.length = n := by
  cases v with
  | bag known => cases h; exact List.Perm.length_eq allowed
  | emptyOnly flag =>
    cases flag with
    | false => contradiction
    | true => cases rows <;> first | contradiction | cases h; rfl

def combined (a b : View) : Option Nat := do return (← a.count) + (← b.count)

/-- If the descriptor already fits, the values of the cells cannot
cause a transfer failure. SELECT INTO always returns one row in FROM. -/
def Premise.summary? (cols : List OutputColumn) : Premise → Option Decision
  | .scan v => some (.success v.count)
  | .twice a b => some (.success (combined a b))
  | .project p v => do
    let .ok plan := resolve p cols | none
    guard (rowResultAccepts (.named cols) plan.fields)
    return .success v.count
  | .firstRow name _ _ => do
    let (field,_) ← find? cols name
    guard (!noEquality field.type.base && integerKey field.type.base)
    return .success (some 1)

def Premise.plan? (cols : List OutputColumn) (i : Premise) :=
  (i.decide? cols).map Decision.fixed <|> i.summary? cols

def Premise.Sound (cols : List OutputColumn) (d : Decision) : Premise → Prop
  | .scan v => ∀ rows, v.Allows rows → d.Accepts (.ok rows)
  | .twice a b => ∀ xs ys, a.Allows xs → b.Allows ys → d.Accepts (.ok (xs ++ ys))
  | .project p v => ∀ rows, v.Allows rows → d.Accepts (evaluate p cols rows)
  | .firstRow name input v => ∀ key rows, input.Allows key → v.Allows rows → NarrowFields cols rows →
    ∃ result, RowCalls.selectInto cols name key rows = some result ∧ d.Accepts result

theorem Premise.fixed (input : Premise) (h : input.decide? cols = some result) :
    input.Sound cols (.fixed result) := by
  cases input with
  | scan v =>
    obtain ⟨_,out,rfl⟩ := Option.map_eq_some_iff.mp h
    intro rows allowed
    rw [← View.projected out allowed,List.map_id]
    rfl
  | twice a b =>
    simp [decide?,Option.bind_eq_some_iff] at h
    obtain ⟨_,one,_,two,rfl⟩ := h
    intro xs ys x y
    rw [← View.projected one x,← View.projected two y,List.map_id,List.map_id]
    rfl
  | project p v => exact fun _ allowed => conflict_sound h allowed
  | firstRow n k v => exact fun _ _ ok allowed narrow => ⟨_,into_sound h ok allowed narrow,rfl⟩

theorem Premise.summary (input : Premise) (h : input.summary? cols = some d) :
    input.Sound cols d := by
  cases input with
  | scan v =>
    cases h
    exact fun rows allowed => ⟨rows,rfl,fun _ eq => View.count_exact allowed eq⟩
  | twice a b =>
    cases h
    intro xs ys x y
    refine ⟨xs ++ ys,rfl,?_⟩
    intro n eq
    simp [combined,Option.bind_eq_some_iff] at eq
    obtain ⟨_,one,_,two,rfl⟩ := eq
    rw [List.length_append,View.count_exact x one,View.count_exact y two]
  | project p v =>
    cases resolved : resolve p cols with
    | error => simp [summary?,resolved] at h
    | ok plan =>
      simp [summary?,resolved,guard,Option.bind_eq_some_iff,Alternative.failure] at h
      obtain ⟨fits,rfl⟩ := h
      intro rows allowed
      rw [emitted resolved fits]
      exact ⟨_,rfl,fun _ eq => by rw [List.length_map,View.count_exact allowed eq]⟩
  | firstRow name k v =>
    simp [summary?,guard,Option.bind_eq_some_iff,Alternative.failure] at h
    obtain ⟨field,⟨i,lookup⟩,⟨ok,integer⟩,rfl⟩ := h
    intro key rows _ _ _
    simp [RowCalls.selectInto,lookup,ok,integer,guard,Decision.Accepts,RowCalls.first]

theorem Premise.sound (input : Premise) (h : input.plan? cols = some d) : input.Sound cols d := by
  cases chosen : input.decide? cols with
  | some result =>
    simp [plan?,chosen] at h
    subst d
    exact input.fixed chosen
  | none =>
    simp [plan?,chosen] at h
    exact input.summary h

/-- Existing ordered observations are also sufficient as bags when the
argument is omitted. Keep complete invocations on their existing path. -/
private def views? (cols : List OutputColumn) (src : Json) (missingArgument : Bool) :
    Option (List View) := do
  if let .ok flags := src.getObjValAs? (List Bool) "scanEmpty" then
    guard (src == Json.mkObj [("scanEmpty",toJson flags)])
    return flags.map View.emptyOnly
  if let .ok bags := src.getObjVal? "bags" then
    guard (src == Json.mkObj [("bags",bags)])
    return (← scans? cols (Json.mkObj [("scans",bags)])).map View.bag
  guard missingArgument
  return (← scans? cols src).map View.bag

private def input? (args nulls : Option Json) : Option Input := do
  if let some vs := args then
    let [key] := (← vs.getArr?.toOption).toList | none
    guard (nulls.all (· == toJson [key == .null]))
    if key == .null then return .known none
    let n ← key.getInt?.toOption
    guard (toJson n == key && int4 n)
    return .known (some n)
  guard (nulls.all fun x => x == toJson [true] || x == toJson [false])
  return if nulls == some (toJson [true]) then .known none else .unknown

def read? (p : RowEntry.Plan r) (cols : List OutputColumn) (doc : Json) : Option Premise := do
  let o ← doc.getObj?.toOption
  guard (o.toList.all fun (k,_) =>
    ["tables","plpgsqlCompositeTypes","routineInvocationArguments","routineInvocationNulls",
      "plpgsqlRowSource"].contains k)
  guard (cols.map (·.name)).Nodup
  let args := o.get? "routineInvocationArguments"
  let nulls := o.get? "routineInvocationNulls"
  let src ← o.get? "plpgsqlRowSource"
  let v ← views? cols src (args.isNone && r.arguments.length == 1)
  let noArgs := args.all (· == .arr #[]) && nulls.all (· == .arr #[])
  match p.use with
  | .scan proof =>
    guard (noArgs && p.header.target == proof.plan.relation)
    match proof.plan.twice,v with
    | false,[a] => return .scan a
    | true,[a,b] => return .twice a b
    | _,_ => none
  | .conflict proof =>
    let [a] := v | none
    let plan := proof.plan
    guard (noArgs && plan.relation == p.header.target && ordinary plan.relation plan.first &&
      ordinary plan.relation plan.second)
    return .project plan a
  | .stream proof =>
    let .firstRow table name := proof.plan | none
    let [a] := v | none
    guard (table == p.header.target && ordinary table name)
    return .firstRow name (← input? args nulls) a
  | _ => none

structure Certificate (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) where
  columns : List OutputColumn
  bound : tableRow? (catalog ++ types) none p.header.target = some columns
  table : tableRow? catalog none p.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r catalog {compositeTypes := types} = some ctx ∧
    ctx.rowResult = some (.named columns) ∧ ctx.rowSet = p.header.many
  nonstrict : p.header.behavior.strict = false
  input : Premise
  read : read? p columns doc = some input
  decision : Decision
  derived : input.plan? columns = some decision

def check? {r : Routine} (p : RowEntry.Plan r) (catalog types : Catalog) (doc : Json) :
    Option (Certificate p catalog types doc) := do
  guard r.properties.isEmpty
  match strict : p.header.behavior.strict, bound : tableRow? (catalog ++ types) none p.header.target with
  | false, some cols =>
    if table : tableRow? catalog none p.header.target = some cols then
      match read : read? p cols doc with
      | some input =>
        match h : input.plan? cols with
        | some out => return ⟨cols,bound,table,p.header.instantiate catalog {compositeTypes := types}
            cols bound,strict,input,read,out,h⟩
        | none => none
      | none => none
    else none
  | _,_ => none

theorem Certificate.sound {p : RowEntry.Plan r} (c : Certificate p catalog types doc) :
    c.input.Sound c.columns c.decision := c.input.sound c.derived

theorem Certificate.unique {p : RowEntry.Plan r} (a b : Certificate p catalog types doc) :
    a.decision = b.decision := by
  have columns := Option.some.inj (a.bound.symm.trans b.bound)
  have input := a.read
  rw [columns,b.read] at input
  have output := a.derived
  rw [columns,← Option.some.inj input,b.derived] at output
  exact (Option.some.inj output).symm

def Certificate.report {p : RowEntry.Plan r} (c : Certificate p catalog types doc) : Json :=
  let fields := match c.decision with
    | .fixed (.ok rows) => [("sqlstate",toJson "00000"),("rows",toJson rows)]
    | .fixed (.error code) => [("sqlstate",toJson code)]
    | .success n => [("sqlstate",toJson "00000"),("rowValues","undetermined")] ++
        (n.map fun count => [("rowCount",toJson count)]).getD []
  Json.mkObj ([("type",toJson p.header.target),("operation",toJson (RowCalls.operation p.use)),
    ("columns",toJson (c.columns.map (·.name)))] ++ fields)

def conditions : List String := [
  "The non-strict declaration is installed. Its named row is a readable table with the supplied live fields. Standard PL/pgSQL settings, operators, casts and UTF8 apply without other errors or hooks.",
  "Each bag contains the complete visible rows of one scan, in arbitrary order. Emptiness flags describe the same scans in query order. An omitted int4 argument ranges over all values consistent with its NULL flag."]

end SQLean.PLpgSQL.ScanPlanning
