import SQLean.InitialCatalog.Settings
import SQLean.PLpgSQL.CommandBinding
import SQLean.PLpgSQL.InvocationFlow

/-! Known inputs at the first dynamic command. Only literal initializers
and a straight sequence of literal assignments can change the environment
before use. The checked program retains those operations, USING expressions,
cursor targets and continuation. -/
namespace SQLean.PLpgSQL.CommandArguments
open Advanced SelectContract

inductive Datum where
  | text (value : Option String)
  | integer (value : Option Int)
  | other
  deriving Repr

structure Slot where
  name : Option Name
  value : Datum
  formal : Bool
  constant : Bool

abbrev Env := List Slot

private def allowed (n : Name) : Bool :=
  RuntimeSQL.simpleIdentifier n && !["found","sqlstate","sqlerrm"].contains n

private def formal (arg : RoutineArgument) (input : Lean.Json) : Option Slot := do
  guard (arg.mode == .input && arg.name.all allowed)
  let value ← match arg.type, input with
    | ⟨.text,[]⟩,.null => pure (Datum.text none)
    | ⟨.text,[]⟩,.str s => do
      guard (!s.contains (Char.ofNat 0) && s.utf8ByteSize ≤ 4096)
      pure (Datum.text (some s))
    | t,x => do
      match ← InvocationFlow.decodeValue t x with
      | .int i => pure (Datum.integer i)
      | _ => pure Datum.other
  return ⟨arg.name,value,true,false⟩

def arguments (args : List RoutineArgument) (schema : String) : Option Env := do
  let doc ← (Lean.Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.toList.all fun (k,_) => ["tables","routineInvocationArguments","routineInvocationNulls"].contains k)
  let some raw := (doc.getObjVal? "routineInvocationArguments").toOption | do
    guard (args.isEmpty && (doc.getObjVal? "routineInvocationNulls").toOption.isNone)
    return []
  let actuals := (← raw.getArr?.toOption).toList
  guard (actuals.length == args.length)
  if let some flags := (doc.getObjVal? "routineInvocationNulls").toOption then
    guard (flags == Lean.toJson (actuals.map fun v => v == .null))
  (args.zip actuals).mapM (fun (a,v) => formal a v)

/-- Check nullness against actual values when both descriptions of the
same call are present. Read-only checks need only the resulting flags. -/
def callNulls (args : List RoutineArgument) (schema : String) (flags : Option (List Bool)) :
    Option (Option (List Bool)) := do
  let doc ← (Lean.Json.parse schema).toOption
  let some raw := (doc.getObjVal? "routineInvocationArguments").toOption | return flags
  let vs := (← raw.getArr?.toOption).toList
  guard (vs.length == args.length)
  let _ ← (args.zip vs).mapM (fun (a,v) => formal {a with name := none} v)
  let actual := vs.map (· == .null)
  guard (flags.all (· == actual))
  return some actual

theorem callNulls_preserves_flags
    (h : callNulls args schema (some flags) = some result) : result = some flags := by
  unfold callNulls at h
  generalize (Lean.Json.parse schema).toOption = doc at h
  cases doc with
  | none => contradiction
  | some d =>
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp [Option.bind_eq_some_iff, guard] at h
      grind
    · simp_all

/-- Translate a supplied vector for a complete session helper to the two
named command fields consumed by the existing session checker. Preserve
the remaining snapshot, including its stock-catalog requirement. Reject a
contradiction instead of selecting an arbitrary source of arguments. -/
def commandSource (args : List RoutineArgument) (schema : String) : Option String := do
  let doc ← (Lean.Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  let text := obj.get? "plpgsqlCommandText"
  let extra := obj.get? "plpgsqlCommandSecondArgument"
  let some raw := obj.get? "routineInvocationArguments" | do
    if text.isSome then
      if let some flags := obj.get? "routineInvocationNulls" then
        guard (flags == Lean.toJson (args.map fun _ => false))
    return schema
  let vs := (← raw.getArr?.toOption).toList
  guard (vs.length == args.length && !vs.contains .null)
  if let some flags := obj.get? "routineInvocationNulls" then
    guard (flags == Lean.toJson (vs.map fun _ => false))
  let .str sql :: rest := vs | none
  guard (rest.length ≤ 1 && text.all (· == .str sql) && extra.all (some · == rest.head?))
  let fields := (obj.erase "routineInvocationArguments").erase "routineInvocationNulls"
  let fields := fields.insert "plpgsqlCommandText" (.str sql)
  let fields := match rest with
    | [v] => fields.insert "plpgsqlCommandSecondArgument" v
    | _ => fields
  return (Lean.Json.obj fields).compress

private def literal (type : DataType) (expr : Option Advanced.Expr) : Option Datum := do
  match type,expr with
  | ⟨.text,[]⟩,some (.literal (.text s)) => return .text (some s)
  | ⟨.int,[]⟩,some (.literal (.int n)) => do
    guard (n ≤ 2147483647)
    return .integer (some n)
  | ⟨.text,[]⟩,none | ⟨.text,[]⟩,some .null => return .text none
  | ⟨.int,[]⟩,none | ⟨.int,[]⟩,some .null => return .integer none
  | _,none => return .other
  | _,_ => none

def localDecl (env : Env) (d : PLDeclaration) : Option Env := do
  let .scalar v := d | none
  guard (!v.notNull && allowed v.name && !env.any (·.name == some v.name))
  return env ++ [⟨some v.name,← literal v.type v.initializer,false,v.constant⟩]

def assign (env : Env) (n : Name) (value : Advanced.Expr) : Option Env := do
  let [v] := env.filter (·.name == some n) | none
  guard (!v.constant && !v.formal)
  let t ← match v.value with
    | .integer _ => pure (⟨.int,[]⟩ : DataType)
    | .text _ => pure (⟨.text,[]⟩ : DataType)
    | .other => none
  let updated ← literal t (some value)
  return env.map fun x => if x.name == some n then {x with value := updated} else x

def read (env : Env) : Advanced.Expr → Option Datum
  | .column none n none => do
    let [v] := env.filter (·.name == some n) | none
    return v.value
  | .parameter (.numbered i) => do
    guard (i > 0)
    let v ← env[i-1]?
    guard v.formal
    return v.value
  | .literal (.text s) => some (.text (some s))
  | .literal (.int n) => if n ≤ 2147483647 then some (.integer (some n)) else none
  | _ => none

private def simple (n : String) : Bool := match n.toList with
  | [] => false
  | c :: rest => (c.isLower || c == '_') && rest.all fun x => x.isLower || x.isDigit || x == '_'

def identifier (s : String) : String :=
  if simple s && !SQLean.InitialCatalog.quoteKeywords.contains s then s
  else "\"" ++ s.replace "\"" "\"\"" ++ "\""

def quotedLiteral (s : String) : String :=
  let body := s.replace "'" "''"
  if body.contains '\\' then "E'" ++ body.replace "\\" "\\\\" ++ "'"
  else "'" ++ body ++ "'"

inductive Problem where
  | nullIdentifier | tooFew | zeroPosition | unfinished | unknown | overflow | widthInput (state : String)
  deriving DecidableEq

def Problem.issue : Problem → Diagnostic
  | .nullIdentifier => ⟨"postgresql.22004","A null value cannot be formatted as an SQL identifier"⟩
  | .tooFew => ⟨"postgresql.22023","Too few arguments for format"⟩
  | .zeroPosition => ⟨"postgresql.22023","Format positions start at one"⟩
  | .widthInput state => ⟨"postgresql." ++ state,"The argument supplying the format width must convert to integer"⟩
  | .overflow => ⟨"postgresql.22003","Format position or width exceeds the integer range"⟩
  | .unknown => ⟨"postgresql.22023","Invalid format conversion or position"⟩
  | .unfinished => ⟨"postgresql.22023","Unterminated format conversion"⟩

def conversion (c : Char) (s : Option String) : Option (Except Problem String) :=
  match c,s with
  | 's',x => some (.ok (x.getD ""))
  | 'L',none => some (.ok "NULL")
  | 'L',some x => some (.ok (quotedLiteral x))
  | 'I',none => some (.error .nullIdentifier)
  | 'I',some x => some (.ok (identifier x))
  | _,_ => none

/-- Width precedes the value in the argument stream. Both can select
an explicit one-based position, independently of each other. -/
inductive Width where
  | fixed (amount : Nat)
  | argument (slot : Option Nat)
  deriving DecidableEq

structure Field where
  slot : Option Nat := none
  left : Bool := false
  width : Width := .fixed 0
  deriving DecidableEq

inductive Mode where
  | ordinary | percent | digits (n : Nat) | numbered (slot : Nat)
  | flags (f : Field) | width (f : Field) (n : Nat)
  | star (f : Field) | starDigits (f : Field) (n : Nat) | specified (f : Field)
  deriving DecidableEq

private def widthValue : Option String → Option (Except Problem Int)
  | none => some (.ok 0)
  | some raw => do
    match LiteralInput.classify .int32 raw with
    | .outside => none
    | .refused state => return .error (.widthInput state)
    | .accepted =>
      let s := raw.trimAscii.toString.replace "_" ""
      let n ← (if s.startsWith "+" then (s.drop 1).toString else s).toInt?
      return .ok n

/-- PostgreSQL counts characters in a padded field. Check the limit in
bytes *before* allocating any spaces. -/
def pad (left : Bool) (width : Int) (s : String) (budget : Nat) : Option String := do
  let count := width.natAbs - s.length
  guard (s.utf8ByteSize + count ≤ budget)
  let spaces := String.ofList (List.replicate count ' ')
  return if left || width < 0 then s ++ spaces else spaces ++ s

def emitField (vs : Array (Option String)) (k : Nat) (f : Field) (c : Char) (budget : Nat) :
    Option (Except Problem (Nat × String)) := do
  if !['s','I','L'].contains c then return .error .unknown
  let mut cursor := k
  let mut width := (0 : Int)
  match f.width with
  | .fixed n => width := Int.ofNat n
  | .argument slot =>
    let j := slot.getD k
    let some raw := vs[j]? | return .error .tooFew
    match ← widthValue raw with
    | .error issue => return .error issue
    | .ok n =>
      width := n
      cursor := j + 1
  let i := f.slot.getD cursor
  let some field := vs[i]? | return .error .tooFew
  match ← conversion c field with
  | .error issue => return .error issue
  | .ok text => return .ok (i+1,← pad f.left width text budget)

private def nextDigit (n : Nat) (c : Char) (build : Nat → Mode) : Except Problem Mode :=
  let v := 10 * n + (c.toNat - '0'.toNat)
  if v > 2147483647 then .error .overflow else .ok (build v)

private inductive Step where
  | literal (c : Char)
  | advance (mode : Mode)
  | emit (f : Field)

private def flags (f : Field) (c : Char) : Except Problem Step :=
  if c == '-' then .ok (.advance (.flags {f with left := true}))
  else if c == '*' then .ok (.advance (.star f))
  else if c.isDigit then (nextDigit 0 c (.width f)).map .advance
  else .ok (.emit f)

private def transition (c : Char) : Mode → Except Problem Step
  | .ordinary => if c == '%' then .ok (.advance .percent) else .ok (.literal c)
  | .percent =>
    if c == '%' then .ok (.literal '%')
    else if c.isDigit then (nextDigit 0 c .digits).map .advance else flags {} c
  | .digits n =>
    if c.isDigit then (nextDigit n c .digits).map .advance
    else if c == '$' then
      if n == 0 then .error .zeroPosition else .ok (.advance (.numbered (n-1)))
    else .ok (.emit {width := .fixed n})
  | .numbered slot => flags {slot := some slot} c
  | .flags f => flags f c
  | .width f n =>
    if c.isDigit then (nextDigit n c (.width f)).map .advance
    else .ok (.emit {f with width := .fixed n})
  | .star f =>
    if c.isDigit then (nextDigit 0 c (.starDigits f)).map .advance
    else .ok (.emit {f with width := .argument none})
  | .starDigits f n =>
    if c.isDigit then (nextDigit n c (.starDigits f)).map .advance
    else if c != '$' then .error .unknown
    else if n == 0 then .error .zeroPosition
    else .ok (.advance (.specified {f with width := .argument (some (n-1))}))
  | .specified f => .ok (.emit f)

/-- The next implicit slot follows the last value. A positional width
changes the implicit value position even if the flag is left-aligned. -/
def render (vs : Array (Option String)) (k : Nat) (mode : Mode) (budget : Nat) :
    List Char → Option (Except Problem (List Char))
  | [] => if mode = .ordinary then some (.ok []) else some (.error .unfinished)
  | c :: cs => do
    match transition c mode with
    | .error issue => return .error issue
    | .ok (.advance m) => render vs k m budget cs
    | .ok (.literal x) => return (← render vs k .ordinary budget cs).map (x :: ·)
    | .ok (.emit f) =>
      match ← emitField vs k f c budget with
      | .error issue => return .error issue
      | .ok (next,text) =>
        return (← render vs next .ordinary (budget - text.utf8ByteSize) cs).map (text.toList ++ ·)

theorem escaped (tail : render vs k .ordinary budget cs = some (.ok rest)) :
    render vs k .ordinary budget ('%' :: '%' :: cs) = some (.ok ('%' :: rest)) := by
  simp [render,transition,tail]
  rfl

theorem numbered_next (arg : vs[i]? = some value)
    (fits : (value.getD "").utf8ByteSize ≤ budget)
    (tail : render vs (i+1) .ordinary (budget-(value.getD "").utf8ByteSize) cs = some (.ok rest)) :
    render vs k (.numbered i) budget ('s' :: cs) =
      some (.ok ((value.getD "").toList ++ rest)) := by
  have eq : emitField vs k {slot := some i} 's' budget = some (.ok (i+1,value.getD "")) := by
    simp [emitField,arg,conversion,pad,fits,guard]
  simp [render,transition,flags,eq,tail]
  rfl

private def fragment (env : Env) (e : Advanced.Expr) : Option (Option String) := do
  match ← read env e with
  | .integer n => return n.map toString
  | .text s => return s
  | .other => none

def formatted (env : Env) (e : Advanced.Expr) : Option (Except Problem String) := do
  let .call path (.literal (.text fmt) :: args) := e | none
  guard ((path == ["format"] || path == ["pg_catalog","format"]) &&
    fmt.utf8ByteSize ≤ 4096 && args.length ≤ 99 && !args.isEmpty)
  let vs ← args.mapM (fragment env)
  guard (vs.all (fun s => s.all (·.utf8ByteSize ≤ 4096)))
  return (← render vs.toArray 0 .ordinary 4096 fmt.toList).map String.ofList

def evaluate (env : Env) : Advanced.Expr → Option (Option String)
  | e@(.call ..) => do
    let .ok text ← formatted env e | none
    return some text
  | .concat a b => do
    let .text x ← read env a | none
    let .text y ← read env b | none
    return (do return (← x) ++ (← y))
  | e => do
    let .text value ← read env e | none
    return value

def command (env : Env) (e : Advanced.Expr) : Option PLCommand := do
  match ← evaluate env e with
  | none => return .runtime .null
  | some text => CommandBinding.template text

def specialize (env : Env) : PLProgram → Option PLProgram
  | .assign n v next => do
    return .assign n v (← specialize (← assign env n v) next)
  | .executeSQL (.runtime e) args dest next => do
    return .executeSQL (← command env e) args dest next
  | .openExecute n scroll (.runtime e) args next => do
    return .openExecute n scroll (← command env e) args next
  | .forExecute label targets (.runtime e) args body next => do
    return .forExecute label targets (← command env e) args body next
  | _ => none

theorem preserve_assignment (changed : assign env n v = some updated)
    (tail : specialize updated rest = some bound) :
    specialize env (.assign n v rest) = some (.assign n v bound) := by
  simp [specialize, changed, tail]

def program (env : Env) : PLProgram → Option PLProgram
  | .declared ds b .done => do return .declared ds (← specialize (← ds.foldlM localDecl env) b) .done
  | .block b .done => do return .block (← specialize env b) .done
  | b => specialize env b

def bind (schema : String) (r : Routine) : Option Routine := do
  guard (r.properties.isEmpty && r.typeColumns.isEmpty && r.defaults.isEmpty && r.writtenTypes.isEmpty)
  let .plpgsql body := r.body | none
  let env ← arguments r.arguments schema
  return {r with body := .plpgsql (← program env body)}

/-- An OPEN keeps its target, scroll mode, USING list and continuation. -/
theorem preserve_open (known : command env e = some sql) :
    specialize env (.openExecute n sc (.runtime e) xs tail) =
      some (.openExecute n sc sql xs tail) := by
  simp [specialize, known]

/-- An unsupported or inconclusive result for the specialized body cannot
turn into a rejection. A diagnostic records the original checker equation. -/
inductive Result (P : Prop) (run : Except Failure (PLift P)) : Option Diagnostic → Prop where
  | valid (cert : P) : Result P run none
  | invalid (rejected : run = .error (.invalid d)) : Result P run (some d)

structure Evidence {α : Type} (binding : Option α)
    (cert : α → Prop) (check : (a : α) → Except Failure (PLift (cert a))) where
  bound : α
  resolved : binding = some bound
  diagnostic : Option Diagnostic
  checked : Result (cert bound) (check bound) diagnostic

private def decideBound {α : Type} (binding : Option α) (cert : α → Prop)
    (check : (a : α) → Except Failure (PLift (cert a))) :
    Option (Evidence binding cert check) := do
  match h : binding with
  | none => none
  | some concrete =>
    match result : check concrete with
    | .ok proof => return ⟨concrete,h,none,.valid proof.down⟩
    | .error (.invalid d) => return ⟨concrete,h,some d,.invalid result⟩
    | _ => none

def routine? (p : Profile) (catalog : Catalog) (ctx : Caller) (r : Routine)
    (schema : String) (fuel : Nat) :=
  decideBound (bind schema r) (fun x => RoutineContract.Certificate p catalog x ctx)
    (fun x => RoutineContract.check p catalog x fuel ctx)

def inline? (p : Profile) (catalog : Catalog) (ctx : Caller) (body : PLProgram)
    (schema : String) (fuel : Nat) :=
  decideBound (do let env ← arguments [] schema; program env body)
    (fun x => PLpgSQL.Certificate p x catalog ctx)
    (fun x => PLpgSQL.check p fuel x catalog ctx)

/-- A conversion can fail before the dynamic statement is parsed.
Only an immediate use with no exception handler has this first-error
certificate. Widths requiring unrepresented conversions or excessive space stay deferred. -/
def firstCommand? (r : Routine) : Option Advanced.Expr := do
  guard (r.properties.isEmpty && r.typeColumns.isEmpty && r.defaults.isEmpty && r.writtenTypes.isEmpty)
  let .plpgsql (.executeSQL (.runtime e) _ _ _) := r.body | none
  return e

structure FormatFailure (r : Routine) (schema : String) where
  env : Env
  supplied : arguments r.arguments schema = some env
  expr : Advanced.Expr
  first : firstCommand? r = some expr
  issue : Problem
  failed : formatted env expr = some (.error issue)

def formatFailure? (r : Routine) (schema : String) : Option (FormatFailure r schema) := do
  match h : arguments r.arguments schema, e : firstCommand? r with
  | some env,some expr =>
    match f : formatted env expr with
    | some (.error issue) => return ⟨env,h,expr,e,issue,f⟩
    | _ => none
  | _,_ => none

end SQLean.PLpgSQL.CommandArguments
