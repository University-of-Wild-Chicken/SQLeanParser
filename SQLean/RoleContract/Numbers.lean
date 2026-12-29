import SQLean.NumericSetting

/-! Numeric role settings run the PostgreSQL check hooks in PGC_S_TEST.
Only the range decision is needed. pg_db_role_setting retains the source
value, even when unit conversion rounded it to a different integer. -/
namespace SQLean.RoleContract.Numbers
open SessionGucContract

def condition := "PostgreSQL 16.15 stock numeric USERSET settings in test mode, 8 kB blocks, prefetch support, ordinary IEEE nearest-even rounding and no additional hooks."

def canonical : String → String
  | "sort_mem" => "work_mem"
  | "vacuum_mem" => "maintenance_work_mem"
  | n => n

/-- Real bounds are in millionths. For unbounded costs the accepted
decimal profile stays strictly within the finite double range. -/
inductive Domain where
  | integer (lo hi : Int) (unit : String) (zeroOrRing : Bool := false)
  | real (lo : Int) (hi : Option Int)
  | delay

def domain? (key : String) : Option Domain :=
  match Stock.number? key with
  | some (.integer lo hi unit) => some (.integer lo hi unit)
  | some (.cost lo hi) => some (.real (lo * 1000000) (hi.map (· * 1000000)))
  | some .timeout => some (.integer 0 2147483647 "ms")
  | some .delay => some .delay
  | none => match key with
    | "geqo_selection_bias" => some (.real 1500000 (some 2000000))
    | "recursive_worktable_factor" => some (.real 1000 (some 1000000000000))
    | "effective_io_concurrency" | "maintenance_io_concurrency" => some (.integer 0 1000 "")
    | "log_parameter_max_length_on_error" => some (.integer (-1) 1073741823 "B")
    | "tcp_keepalives_count" => some (.integer 0 2147483647 "")
    | "tcp_keepalives_idle" | "tcp_keepalives_interval" => some (.integer 0 2147483647 "s")
    | "tcp_user_timeout" => some (.integer 0 2147483647 "ms")
    | "temp_buffers" => some (.integer 100 1073741823 "8kB")
    | "vacuum_buffer_usage_limit" => some (.integer 0 16777216 "kB" true)
    | _ => none

/-- A nonzero vacuum ring must be at least 128 kB, after conversion. -/
def allowed (lo hi : Int) (ring : Bool) (n : Int) : Bool :=
  decide (lo ≤ n ∧ n ≤ hi) && (!ring || n == 0 || decide (128 ≤ n))

theorem allowed_iff :
    allowed lo hi ring n = true ↔ lo ≤ n ∧ n ≤ hi ∧ (ring = true → n = 0 ∨ 128 ≤ n) := by
  cases ring <;> simp [allowed,and_assoc]

private def memory : String → Option Nat
  | "B" => some 1
  | "kB" => some 1024
  | "MB" => some 1048576
  | "GB" => some 1073741824
  | "TB" => some 1099511627776
  | _ => none

inductive Failure where
  | invalid
  | outside
  deriving Repr, DecidableEq

abbrev Result := Except Failure

private def within (b : Bool) : Result Unit := unless b do throw .outside
private def invalid {α : Type} : Result α := throw .invalid

private structure Magnitude where
  negative : Bool
  amount : Nat
  divisor : Nat
  suffix : String

private def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

/-- Bound the decimal mantissa and exponent. Leave hex notation open. The
integer reader starts in base zero. An invalid octal digit terminates
strtol before any following decimal point can switch it to strtod. -/
private def magnitude (text : String) (integer : Bool) : Result Magnitude := do
  let raw := text.trimAscii.toString
  within (!raw.toList.any (fun c => c.toNat == 11 || c.toNat == 12))
  let neg := raw.startsWith "-"
  let chars := if neg || raw.startsWith "+" then raw.toList.tail else raw.toList
  let (ds,tail) := chars.span Char.isDigit
  let dot := tail.head? == some '.'
  let (frac,rest) := if dot then tail.tail.span Char.isDigit else ([],tail)
  within (ds.length ≤ 12 && frac.length ≤ 6)
  if ds.isEmpty && frac.isEmpty then invalid
  -- With no digits strtol leaves its pointer at the original first byte.
  -- Only an initial dot can send such a value to the decimal reader.
  if integer && ds.isEmpty && !text.startsWith "." then invalid
  let octal := integer && ds.length > 1 && ds.head? == some '0'
  if octal && ds.any (· > '7') then invalid
  let scientific := rest.head? == some 'e' || rest.head? == some 'E'
  let (power,unit) ← if scientific then do
      let es := rest.tail
      let down := es.head? == some '-'
      let (digits,unit) := (if down || es.head? == some '+' then es.tail else es).span Char.isDigit
      let some k := (String.ofList digits).toNat? | invalid
      within (k ≤ 12)
      pure (signed down k,unit)
    else pure (0,rest)
  let suffix := (String.ofList unit).trimAscii.toString
  within (!(ds == ['0'] && suffix.length > 1 && ["x","X","b","B"].any (fun x => suffix.startsWith x)))
  let base := if octal && !dot && !scientific then 8 else 10
  let n := (ds ++ frac).foldl (fun a c => a * base + (c.toNat - '0'.toNat)) 0
  let places := Int.ofNat frac.length - power
  let amount := n * 10 ^ (-places).toNat
  within (places ≤ 6 && amount ≤ 999999999999)
  return ⟨neg,amount,10 ^ places.toNat,suffix⟩

/-- Exact whole steps in the unit immediately below the input unit.
For example a fractional second must resolve to whole milliseconds. -/
private def micros (m : Magnitude) : Result Nat := do
  let (count,size) ← match m.suffix with
    | "d" => pure (24,3600000000)
    | "h" => pure (60,60000000)
    | "min" => pure (60,1000000)
    | "s" => pure (1000,1000)
    | "ms" => pure (1000,1)
    | "us" => pure (1,1)
    | _ => invalid
  within (m.amount * count % m.divisor == 0)
  return m.amount * count / m.divisor * size

/-- PostgreSQL rounds a suffixed quantity to the next smaller unit
before rounding to catalog units. Both divisions use nearest-even. -/
private def units (m : Magnitude) (unit : String) : Result Nat := do
  if m.suffix.isEmpty then return roundedBlocks m.amount m.divisor
  if unit == "s" || unit == "ms" then
    let us ← micros m
    let block := if unit == "s" then 1000000 else 1000
    -- A reciprocal conversion can lose a half-unit tie in binary.
    within (us % block != block / 2 || unit == m.suffix)
    return roundedBlocks us block
  let some block := (if unit == "8kB" then some 8192 else memory unit) | invalid
  let some scale := memory m.suffix | invalid
  if scale == 1 then return roundedBlocks m.amount (m.divisor * block)
  let smaller := roundedBlocks (m.amount * 1024) m.divisor
  return roundedBlocks (smaller * (scale / 1024)) block

def validate (domain : Domain) (text : String) : Result Bool := do
  within (text.utf8ByteSize ≤ 64)
  match domain with
  | .integer lo hi unit ring =>
    let m ← magnitude text true
    return allowed lo hi ring (signed m.negative (← units m unit))
  | .real lo hi =>
    let m ← magnitude text false
    if !m.suffix.isEmpty then invalid
    let value := signed m.negative (m.amount * (1000000 / m.divisor))
    return decide (lo ≤ value) && hi.all (fun upper => decide (value ≤ upper))
  | .delay =>
    let m ← magnitude text false
    if m.negative && m.amount != 0 then
      -- A negative fractional unit might round to zero.
      if !m.suffix.isEmpty then discard (micros m)
      return false
    if m.suffix.isEmpty then return decide (m.amount ≤ 100 * m.divisor)
    return decide ((← micros m) ≤ 100000)

def check (key text : String) : Option Bool := do
  let d ← domain? key
  match validate d text with
  | .ok b => some b
  | .error .invalid => some false
  | .error _ => none

theorem check_iff :
    check key text = some true ↔ ∃ d, domain? key = some d ∧ validate d text = .ok true := by
  cases h : domain? key with
  | none => simp [check,h]
  | some d =>
    cases v : validate d text with
    | ok b => simp [check,h,v]
    | error e => cases e <;> simp [check,h,v]

end SQLean.RoleContract.Numbers
