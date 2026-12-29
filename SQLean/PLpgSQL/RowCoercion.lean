import SQLean.PLpgSQL.RowEntry
import SQLean.SelectContract.LiteralInput

/-! Converting literal rows at the PL/pgSQL invocation boundary. The
declaration supplies the evaluation path (ordinary assignment, explicit
cast, or anonymous record). The caller supplies the visible attributes of
the bound named row in physical order, with dropped fields omitted. -/
namespace SQLean.PLpgSQL.RowCoercion
open Advanced SelectContract BodyTransfer RowEntry
open Lean (Json toJson)

abbrev Cell := Except String Json
abbrev Result := Except String (List Json)

/-- In a non-strict assignment PL/pgSQL ignores excess source fields,
assigns NULL to missing fields and converts matched fields left to right.
Each conversion is partial. A missing rule for an unreachable conversion
cannot hide a known earlier error. -/
def assign (width : Nat) (a b : Option Cell) : Option Result :=
  match width, a with
  | 0, _ => some (.ok [])
  | _ + 1, none => none
  | _ + 1, some (.error code) => some (.error code)
  | 1, some (.ok v) => some (.ok [v])
  | n + 2, some (.ok v) => b.map (fun c => c.map (fun w => v :: w :: List.replicate n Json.null))

theorem assign_iff (a b : Option Cell) (n : Nat) (row : List Json) :
    assign (n + 2) a b = some (.ok row) ↔
      ∃ x y, a = some (.ok x) ∧ b = some (.ok y) ∧ row = x :: y :: List.replicate n Json.null := by
  cases a with
  | none => simp [assign]
  | some x =>
    cases x <;> cases b with
    | none => simp [assign]
    | some y => cases y <;> simp [assign, Except.map, eq_comm]

theorem assignment_first (n : Nat) (code : String) (b : Option Cell) :
    assign (n+1) (some (.error code)) b = some (.error code) := by
  cases n <;> rfl

/-- A bare string literal in an explicit ROW cast is resolved during
analysis, before checking for extra target fields and before evaluating
the first field. A typed VARCHAR expression defers conversion to execution. -/
def castRow (literal : Bool) (width : Nat) (a b : Option Cell) : Option Result :=
  if width < 2 then some (.error "42846")
  else if literal then
    match b with
    | some (.error code) => some (.error code)
    | some (.ok _) => if width == 2 then assign 2 a b else some (.error "42846")
    | none => none
  else if width == 2 then assign 2 a b else some (.error "42846")

theorem cast_literal_first (n : Nat) (code : String) (a : Option Cell) :
    castRow true (n+2) a (some (.error code)) = some (.error code) := by
  simp [castRow, show ¬ n + 2 < 2 by omega]

theorem cast_typed_width (n : Nat) (a b : Option Cell) :
    castRow false (n+3) a b = some (.error "42846") := by
  simp [castRow]

theorem cast_typed_first (code : String) (b : Option Cell) :
    castRow false 2 (some (.error code)) b = some (.error code) := rfl

def characters (explicit fixed : Bool) (width : Nat) (s : String) : Cell :=
  if !explicit && !(s.drop width).toString.toList.all (· == ' ') then .error "22001"
  else
    let clipped := (s.take width).toString
    .ok (.str (if fixed then clipped ++ String.ofList (List.replicate (width - s.length) ' ') else clipped))

theorem discard_spaces (s : String) (w : Nat) (fixed : Bool) :
    characters false fixed w s = .error "22001" ↔
      (s.drop w).toString.toList.all (· == ' ') = false := by
  unfold characters
  cases (s.drop w).toString.toList.all (· == ' ') <;> simp

private def exactNumber? (t : ScalarType) (s : String) : Option Cell := do
  match LiteralInput.classify t s with
  | .refused code => return .error code
  | .outside => none
  | .accepted =>
    let digits := s.trimAscii.toString
    let n ← (digits.dropPrefix "+").toString.toInt?
    -- Only emit floating-point values with an exact JSON integer image.
    if t == .real then guard (n.natAbs ≤ 2^24)
    if t == .doublePrecision then guard (n.natAbs ≤ 2^53)
    return .ok (toJson n)

def convert? (explicit : Bool) (t : ScalarType) (s : String) : Option Cell := do
  match t with
  | .text | .varchar [] | .char [] => return .ok (.str s)
  | .varchar [n] | .char [n] =>
    guard (n > 0 && n ≤ 10485760)
    let fixed := t == .char [n]
    guard (!fixed || n ≤ 4096)
    return characters explicit fixed n s
  | .bool =>
    if !LiteralInput.boolean s then return .error "22P02"
    let v := s.trimAscii.toString.toLower
    return .ok (toJson ("true".startsWith v || "yes".startsWith v || v == "1" || v == "on"))
  | .smallInt | .int32 | .int64 | .real | .doublePrecision | .numeric [] => exactNumber? t s
  | _ => none

/-- The explicit integer-to-boolean cast tests for nonzero. Ordinary
assignment through text input accepts only the spellings zero and one. -/
def first? (explicit : Bool) (t : ScalarType) (n : Nat) : Option Cell :=
  if explicit && t == .bool then some (.ok (toJson (n != 0)))
  else convert? explicit t (toString n)

def row? (explicit literal : Bool) (row : PairValue) (types : List ScalarType) : Option Result :=
  let a := types[0]?.bind (fun t => first? explicit t row.number)
  let b := types[1]?.bind (fun t => convert? explicit t row.label)
  if explicit then castRow literal types.length a b else assign types.length a b

def bareLabel (r : Routine) : Bool :=
  r.body matches .plpgsql (.returnValue (.cast (.row [_,.literal (.text _)]) _) .done)

/-- Called only after the existing integer/varchar layouts have been
checked. An anonymous typed pair must still match both fields by position
and type. No field coercion or arity adjustment occurs on this path. -/
def run? (r : Routine) (cols : List OutputColumn) (plan : PairPlan) :
    Option (Except String (List (List Json))) := do
  let types := cols.map (·.type.base)
  match plan, conversion r with
  | .typed row, .assignment => return (← row? false false row types).map List.singleton
  | .typed row, .explicitCast => return (← row? true (bareLabel r) row types).map List.singleton
  | .typed _, .anonymous | .loop .., _ =>
    guard (!rowResultAccepts (.named cols) plain.columns)
    return .error "42804"
  | .unknown _, .anonymous => return .error "42804"
  | _, _ => none

end SQLean.PLpgSQL.RowCoercion
