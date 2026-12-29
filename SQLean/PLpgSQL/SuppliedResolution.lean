import SQLean.PLpgSQL.Initial
import SQLean.PLpgSQL.InvocationFlow

/-! A supplied caller can describe anonymous composite arguments or
certify a closed negative routine lookup. Neither judgment can use the
empty table list alone. -/
namespace SQLean.PLpgSQL.SuppliedResolution
open Advanced SelectContract
open Lean (Json toJson)

inductive Width where
  | int2 | int4 | int8
  deriving BEq, DecidableEq

def Width.bound : Width → Int
  | .int2 => 32768
  | .int4 => 2147483648
  | .int8 => 9223372036854775808

structure Field where
  width : Width
  value : Option Int

private def decodeField (name value : Json) : Option Field := do
  let width ← match name with
    | .str "smallint" => some Width.int2
    | .str "integer" => some Width.int4
    | .str "bigint" => some Width.int8
    | _ => none
  match value with
  | .null => return ⟨width,none⟩
  | .num ⟨n,0⟩ =>
    guard (-width.bound ≤ n && n < width.bound)
    return ⟨width,some n⟩
  | _ => none

private def decodeFields (types args : Json) : Option (List Field) := do
  let names := (← types.getArr?.toOption).toList
  let values := (← args.getArr?.toOption).toList
  guard (!names.isEmpty && names.length ≤ 32 && names.length == values.length)
  (names.zip values).mapM fun (n,v) => decodeField n v

private def twoRows? (schema : String) : Option (List Field × List Field) := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all fun (k,_) =>
    ["tables","routineInvocationArguments","plpgsqlRecordArgumentTypes","routineInvocationNulls"].contains k)
  if let some flags := obj.get? "routineInvocationNulls" then guard (flags == toJson [false,false])
  let [a,b] := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList | none
  let [x,y] := (← (doc.getObjVal? "plpgsqlRecordArgumentTypes" >>= Json.getArr?).toOption).toList | none
  return (← decodeFields x a,← decodeFields y b)

/-- A composite comparison uses the selected column's ordering. A NULL
attribute sorts after every non-null attribute. Different attribute
types and a different number of attributes matter only when reached. -/
inductive Comparison where
  | less | equal | greater | typeMismatch | widthMismatch
  deriving BEq, DecidableEq

def fieldOrder (a b : Field) : Comparison :=
  if a.width != b.width then .typeMismatch
  else match a.value,b.value with
  | none,none => .equal
  | none,some _ => .greater
  | some _,none => .less
  | some n,some m => if n < m then .less else if m < n then .greater else .equal

inductive Compared : List Field → List Field → Comparison → Prop where
  | same : Compared [] [] .equal
  | short : Compared [] (b::bs) .widthMismatch
  | long : Compared (a::as) [] .widthMismatch
  | first (decision : fieldOrder a b = c) (different : c ≠ .equal) : Compared (a::as) (b::bs) c
  | later (same : fieldOrder a b = .equal) (remaining : Compared as bs c) : Compared (a::as) (b::bs) c

def compareRows : (a b : List Field) → {c // Compared a b c}
  | [],[] => ⟨_,.same⟩
  | [],_::_ => ⟨_,.short⟩
  | _::_,[] => ⟨_,.long⟩
  | x::xs,y::ys =>
    if same : fieldOrder x y = .equal then
      let next := compareRows xs ys
      ⟨_,.later same next.property⟩
    else ⟨_,.first rfl same⟩

private def entryHeader (r : Routine) : Bool :=
  r.schema.all (· == "public") && TableNamespace.idOK r.name && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && r.defaults.isEmpty

private def recordOp? (r : Routine) : Option BinOp := do
  let record : RoutineArgument := ⟨none,⟨.named none "record",[]⟩,.input⟩
  guard (entryHeader r && r.arguments == [record,record] && r.properties.isEmpty &&
    (r.result == .scalar ⟨.bool,[]⟩ || r.result == .scalar ⟨.named none "bool",[]⟩))
  let .plpgsql (.raiseMessage .notice msg args
      (.returnValue (.binary op (.parameter (.numbered 1)) (.parameter (.numbered 2))) .done)) := r.body | none
  guard (formatSlots msg.toList == 2 && args == [.parameter (.numbered 1),.parameter (.numbered 2)] &&
    [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op)
  return op

structure RecordCall (schema : String) (r : Routine) where
  op : BinOp
  program : recordOp? r = some op
  left : List Field
  right : List Field
  supplied : twoRows? schema = some (left,right)
  result : Comparison
  proof : Compared left right result

def recordCall? (schema : String) (r : Routine) : Option (RecordCall schema r) := do
  match program : recordOp? r, supplied : twoRows? schema with
  | some op,some (a,b) =>
    let answer := compareRows a b
    return ⟨op,program,a,b,supplied,answer.val,answer.property⟩
  | _,_ => none

def RecordCall.issue {schema r} (c : RecordCall schema r) : Option Diagnostic :=
  match c.result with
  | .typeMismatch => some ⟨"postgresql.42804","Record columns reached by the comparison have different types"⟩
  | .widthMismatch => some ⟨"postgresql.42804","Equal leading fields are followed by a width mismatch"⟩
  | _ => none

private def test (op : BinOp) (order : Comparison) : Bool :=
  match op with
  | .eq => order == .equal
  | .ne => order != .equal
  | .lt => order == .less
  | .le => order != .greater
  | .gt => order == .greater
  | .ge => order != .less
  | _ => false

def RecordCall.report {schema r} (c : RecordCall schema r) : Json :=
  Json.mkObj ([("stage",toJson "function-invocation"),("rule",toJson "composite-comparison"),
    ("selfRegistry",toJson false),("recordWidths",toJson [c.left.length,c.right.length])] ++
    if c.issue.isSome then [] else [("value",toJson (test c.op c.result))])

def recordConditions := [
  "After installation the two arguments are non-null anonymous records with the supplied ordered integer fields. Individual fields may be NULL.",
  "The comparison uses the stock PostgreSQL 16.15 record operators and integer ordering. No dropped fields, expression side effects or custom output hooks are involved."]

def comparisonRequirements? (r : Routine) : Option Json := do
  let op ← recordOp? r
  let symbol ← match op with
    | .eq => some "=" | .ne => some "<>" | .lt => some "<" | .le => some "<="
    | .gt => some ">" | .ge => some ">=" | _ => none
  return Json.mkObj [("kind","composite-comparison"),("stage","function-invocation"),
    ("invocation","unresolved"),("operator",toJson symbol),("conditions",toJson recordConditions),
    ("obligations",toJson ["Supply two field vectors and their ordered plpgsqlRecordArgumentTypes.",
      "Compare left to right with NULL fields last. Type and arity mismatches matter only if reached."])]

/- A supplied registry on its own need not be exhaustive. Require both
the installed routine and a closed lookup (including type coercion)
for this particular unqualified callee. -/
private def actual (t : DataType) (v : Json) : Bool :=
  match t with
  | ⟨.bytea,[]⟩ => v == .null
  | ⟨.named none "float8",[]⟩ => (InvocationFlow.decodeValue ⟨.int,[]⟩ v).isSome
  | ⟨.text,[]⟩ | ⟨.named none "refcursor",[]⟩ =>
    match v with
    | .null => true
    | .str s => s.utf8ByteSize ≤ 4096 && !s.contains '\u0000'
    | _ => false
  | ⟨.named none "bool",[]⟩ => (InvocationFlow.decodeValue ⟨.bool,[]⟩ v).isSome
  | ⟨.bool,[]⟩ | ⟨.int,[]⟩ => (InvocationFlow.decodeValue t v).isSome
  | _ => false

private def supplied? (schema : String) (r : Routine) : Option Name := do
  let doc ← (Json.parse schema).toOption
  let obj ← doc.getObj?.toOption
  guard (obj.get? "tables" == some (.arr #[]) && obj.toList.all fun (k,_) =>
    ["tables","routineRegistry","plpgsqlRoutineAbsence","routineInvocationArguments","routineInvocationNulls"].contains k)
  let values := (← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption).toList
  guard (values.length == r.arguments.length &&
    (r.arguments.zip values).all fun (a,v) => a.mode == .input && actual a.type v)
  if let some flags := obj.get? "routineInvocationNulls" then guard (flags == toJson (values.map (· == .null)))
  let some reg ← (CallContract.decodeRegistry schema).toOption | none
  guard (reg.searchPath == ["pg_catalog","public"] && reg.dropConditions.isNone &&
    reg.definitions == [{r with schema := some "public"}])
  let lookup ← obj.get? "plpgsqlRoutineAbsence"
  let callee ← (lookup.getObjValAs? String "name").toOption
  guard (TableNamespace.idOK callee && lookup == Json.mkObj [("name",toJson callee),("complete",toJson true),
    ("visibleType",toJson false),("publicUsage",toJson true)])
  return callee

structure FirstCall where
  locals : Locals
  name : Name
  args : List Advanced.Expr
  protectedBy : Option (PLHandlers × PLProgram)

private def reference (locals : Locals) : Advanced.Expr → Bool
  | .column none n none => locals.any (·.name == n)
  | .parameter (.numbered n) => locals.any (·.name == "$" ++ toString n)
  | _ => false

/-- The initializers are total, there is no range variable in the call,
and only a total rpad assignment or unconditional notice may precede it.
For a range-function query PostgreSQL binds the inner call first. -/
private def first? (r : Routine) (ctx : Context) : Option FirstCall := do
  guard (entryHeader r && RoutineContract.headerSupported r &&
    (r.result matches .scalar ⟨.int,[]⟩ | .scalar ⟨.text,[]⟩ | .scalar ⟨.jsonb,[]⟩ | .voidFunction |
      .scalar ⟨.named none "bool",[]⟩ | .scalar ⟨.named none "refcursor",[]⟩) &&
    (r.properties.isEmpty || r.properties == [.volatility "immutable"]) &&
    r.arguments.all (fun a => a.name.all fun n => !n.startsWith "$" && n != "found"))
  let .plpgsql b := r.body | none
  let (ds,body,handlers) ← match b with
    | .handled ds a hs n => some (ds,a,some (hs,n))
    | .declared ds (.handled [] a hs n) .done => some (ds,a,some (hs,n))
    | .declared ds a .done => some (ds,a,none)
    | a => some ([],a,none)
  guard (handlers.all fun (hs,_) => knownHandlers hs)
  let mut locals := ctx.entryLocals
  let mut names : List Name := []
  for decl in ds do
    if let .recordVar n := decl then
      -- This unassigned record cannot be read as a scalar. A later FETCH
      -- is unreachable because opening/resolving the helper failed.
      guard (handlers.isNone && localNameValid n && !n.startsWith "$" && !names.contains n &&
        !locals.any (·.name == n) && n != "found")
      names := n :: names
      continue
    let .scalar d := decl | none
    guard (localNameValid d.name && !d.name.startsWith "$" && !names.contains d.name &&
      (!locals.any (·.name == d.name) || (handlers.isNone && d.type.name == .named none "refcursor")) &&
      !["sqlerrm","sqlstate","found"].contains d.name && !d.constant && !d.notNull &&
      d.type.modifiers.isEmpty && (d.type.name matches .int | .text | .jsonb | .bytea | .array .int | .named none "refcursor") &&
      (d.initializer.isNone || (d.type.name == .jsonb &&
        d.initializer == some (.cast (.literal (.text "[]")) ⟨.jsonb,[]⟩))))
    names := d.name :: names
    locals := bindLocal locals d (← localScalarType d.type)
  let operation ← match body with
    | .raiseMessage .notice msg [] next => do guard (!msg.contains '%'); pure next
    | _ => some body
  let (name,args) ← match operation with
    | .assign dest (.call ["rpad"] [.concat (.concat (.concat (.column none a none)
        (.literal (.text sep))) (.column none b none)) (.literal (.text last)),.literal (.int size)])
        (.branch (.call [name] args) _ _ _) => do
      -- Concatenation and rpad are total on these bounded text arguments
      -- (including SQL NULL). No other preceding assignment is skipped.
      guard (size ≤ 4096 && sep.utf8ByteSize ≤ 128 && last.utf8ByteSize ≤ 128 &&
        [a,b,dest].all fun n => (locals.find? (·.name == n)).any fun v =>
          v.type.base == .text && !v.constant)
      pure (name,args)
    | .assign n (.fieldSelect (.call [name] args) _) _ | .assign n (.call [name] args) _ => do
      guard (locals.any fun v => v.name == n && !v.constant)
      pure (name,args)
    | .perform (.call [name] args) _ | .returnValue (.call [name] args) _ => some (name,args)
    | .forQuery none [n] q _ _ => do
      guard (locals.any (·.name == n))
      let .select sel := q.body | none
      guard (q == {body := .select {items := [.all none none], source := sel.source}})
      let some (.rangeFunction (.call ["jsonb_array_elements"] [.call [name] args]) _ [] false false) := sel.source | none
      pure (name,args)
    | _ => none
  guard (args.all (reference locals))
  return ⟨locals,name,args,handlers⟩

private def scope (r : Routine) (p : FirstCall) : Initial.Scope :=
  {self := some r.name, scalars := p.locals.map (·.name)}

inductive Exit (ctx : Context) (locals : Locals) : Option (PLHandlers × PLProgram) → Type where
  | direct : Exit ctx locals none
  | missed (h : Initial.choose "42883" hs = none) : Exit ctx locals (some (hs,next))
  | caught (h : Initial.Recovery ctx locals "42883" hs next) : Exit ctx locals (some (hs,next))

structure AbsentCall (schema : String) (r : Routine) where
  ctx : Context
  inputs : RoutineContract.plContext? r = some ctx
  plan : FirstCall
  entry : first? r ctx = some plan
  closure : supplied? schema r = some plan.name
  failure : Initial.missingCall (scope r plan) [plan.name] plan.args = some (.lookup (.noRoutine plan.name))
  branch : Exit ctx plan.locals plan.protectedBy

private def branch? (ctx : Context) (locals : Locals) :
    (h : Option (PLHandlers × PLProgram)) → Option (Exit ctx locals h)
  | none => some .direct
  | some (hs,next) => do
    if miss : Initial.choose "42883" hs = none then return .missed miss
    let recovery ← Initial.recovery ctx locals "42883" hs next
    match recovery.choice.action with
    | .returnValue (.literal (.int _)) .done => pure ()
    | .diagnostics true _ (.raiseMessage .notice _ _ .done) =>
      guard (ctx.result.isNone && next == .done)
    | _ => none
    return .caught recovery

/-- All program-side evidence for the first callee, prior to any
assumption about its presence in a particular caller's registry. -/
structure OpenCall (r : Routine) where
  ctx : Context
  inputs : RoutineContract.plContext? r = some ctx
  plan : FirstCall
  entry : first? r ctx = some plan
  failure : Initial.missingCall (scope r plan) [plan.name] plan.args = some (.lookup (.noRoutine plan.name))
  branch : Exit ctx plan.locals plan.protectedBy

def openCall? (r : Routine) : Option (OpenCall r) := do
  match inputs : RoutineContract.plContext? r with
  | none => none
  | some ctx =>
    match entry : first? r ctx with
    | none => none
    | some p =>
      match failed : Initial.missingCall (scope r p) [p.name] p.args with
      | none => none
      | some _ =>
        let h := (Initial.missingCall_bound failed).2.2.2
        return ⟨ctx,inputs,p,entry,failed.trans (congrArg some h),← branch? ctx p.locals p.protectedBy⟩

def OpenCall.specialize (w : OpenCall r) (closed : supplied? schema r = some w.plan.name) :
    AbsentCall schema r :=
  ⟨w.ctx,w.inputs,w.plan,w.entry,closed,w.failure,w.branch⟩

def absentCall? (schema : String) (r : Routine) : Option (AbsentCall schema r) := do
  let w ← openCall? r
  if closed : supplied? schema r = some w.plan.name then return w.specialize closed
  none

def Exit.action? {ctx locals h} : Exit ctx locals h → Option PLProgram
  | .caught proof => some proof.choice.action
  | _ => none

def AbsentCall.issue {schema r} (c : AbsentCall schema r) : Option Diagnostic :=
  match c.branch.action? with
  | some _ => none
  | none => some ⟨"postgresql.42883",s!"No visible routine or type resolves '{c.plan.name}'"⟩

def AbsentCall.report {schema r} (c : AbsentCall schema r) : Json :=
  let extra := match c.branch.action? with
    | some action =>
      match action with
      | .returnValue (.literal (.int n)) .done => [("value",toJson n)]
      | .diagnostics true entries _ => [("diagnosticCount",toJson entries.length)]
      | _ => []
    | none => []
  Json.mkObj ([("stage",toJson "function-invocation"),("rule",toJson "closed-callee-lookup"),
    ("selfRegistry",toJson true),("callee",toJson c.plan.name),("sqlstate",toJson "42883"),
    ("caught",toJson c.issue.isNone)] ++ extra)

def absenceConditions := [
  "After successful compilation and installation the supplied registry identifies the invoked function in public. Its input values, namespace access and search path are fixed.",
  "The supplied negative lookup covers every visible overload and coercion type for this callee, including temporary types. PostgreSQL 16.15 builtins, privileges and PL/pgSQL error handling are stock. No resource, cancellation or hook failure occurs."]

/-- Bounded integer-valued float8 inputs, comparison and subtraction
are exact. The recursive arm needs a closed lookup. The base arm never
resolves the callee and consequently needs no registry. -/
structure Guarded where
  name : Name
  value : Option Int
  bound : Nat
  step : Nat

def guardShape? (r : Routine) : Option (Name × Nat × Nat) := do
  let t : DataType := ⟨.named none "float8",[]⟩
  guard (entryHeader r && r.properties.isEmpty &&
    r.arguments == [⟨none,t,.input⟩] && r.result == .scalar t)
  let arg := Advanced.Expr.parameter (.numbered 1)
  let .plpgsql (.branch (.binary .gt a (.literal (.int n)))
      (.returnValue (.call [name] [.binary .sub b (.literal (.int step))]) .done)
      (.returnValue c .done) .done) := r.body | none
  guard (TableNamespace.idOK name && a == arg && b == arg && c == arg && n ≤ 2147483647 && step ≤ 2147483647)
  return (name,n,step)

private def guarded? (schema : String) (r : Routine) : Option Guarded := do
  let (name,n,step) ← guardShape? r
  let obj ← (Json.parse schema >>= Json.getObj?).toOption
  let raw ← obj.get? "routineInvocationArguments"
  let [v] := (← raw.getArr?.toOption).toList | none
  let .int value ← InvocationFlow.decodeValue ⟨.int,[]⟩ v | none
  if let some flags := obj.get? "routineInvocationNulls" then guard (flags == toJson [value.isNone])
  guard (obj.get? "tables" == some (.arr #[]))
  if !value.any (fun x => x > Int.ofNat n) then guard (obj.toList.all fun (k,_) =>
    ["tables","routineInvocationArguments","routineInvocationNulls"].contains k)
  return ⟨name,value,n,step⟩

inductive GuardedExit (schema : String) (r : Routine) (g : Guarded) where
  | base (skip : g.value.any (fun x => x > Int.ofNat g.bound) = false)
  | lookup (value : Int) (given : g.value = some value) (take : value > g.bound)
      (absent : supplied? schema r = some g.name)
      (other : g.name ≠ r.name)
      (noRoutine : g.name ∉ InitialCatalog.routineNames)
      (noType : g.name ∉ InitialCatalog.catalogNames)

structure GuardedCall (schema : String) (r : Routine) where
  plan : Guarded
  checked : guarded? schema r = some plan
  selected : GuardedExit schema r plan

def guardedCall? (schema : String) (r : Routine) : Option (GuardedCall schema r) := do
  match shape : guarded? schema r with
  | none => none
  | some g =>
    if skip : g.value.any (fun x => x > Int.ofNat g.bound) = false then return ⟨g,shape,.base skip⟩
    match input : g.value with
    | none => none
    | some value =>
      if lookup : value > g.bound ∧ supplied? schema r = some g.name ∧ g.name ≠ r.name ∧
          g.name ∉ InitialCatalog.routineNames ∧ g.name ∉ InitialCatalog.catalogNames then
        return ⟨g,shape,.lookup value input lookup.1 lookup.2.1 lookup.2.2.1 lookup.2.2.2.1 lookup.2.2.2.2⟩
      none

def GuardedCall.issue {schema r} (c : GuardedCall schema r) : Option Diagnostic :=
  match c.selected with
  | .base _ => none
  | .lookup .. => some ⟨"postgresql.42883",s!"No visible routine or type resolves '{c.plan.name}'"⟩

def GuardedCall.report {schema r} (c : GuardedCall schema r) : Json :=
  Json.mkObj ([("stage",toJson "function-invocation"),("rule",toJson "float8-branch"),
    ("selfRegistry",toJson c.issue.isSome)] ++
    match c.selected with
    | .base _ => [("value",toJson c.plan.value)]
    | .lookup n .. => [("callee",toJson c.plan.name),("calleeArgument",toJson (n - Int.ofNat c.plan.step))])

def GuardedCall.conditions {schema r} (c : GuardedCall schema r) : List String :=
  ["One invocation after installation, with SQL NULL or an exactly representable integer-valued float8 argument and stock PostgreSQL 16.15 comparisons and subtraction."] ++
    if c.issue.isSome then absenceConditions else []

theorem OpenCall.caught_iff {schema r} (w : OpenCall r)
    (closed : supplied? schema r = some w.plan.name) :
    (w.specialize closed).issue.isNone = true ↔ w.branch.action?.isSome = true := by
  unfold AbsentCall.issue OpenCall.specialize
  cases w.branch.action? <;> rfl

def OpenCall.report (w : OpenCall r) := Json.mkObj [
  ("kind","callee-lookup"),("stage","function-invocation"),("callee",toJson w.plan.name),
  ("arity",toJson w.plan.args.length),("caughtIfMissing",toJson w.branch.action?.isSome),
  ("conditions",toJson absenceConditions),
  ("obligations",toJson ["Supply routineInvocationArguments and a registry containing this routine. Close all visible overloads and coercion types of the first callee with plpgsqlRoutineAbsence."])]

structure OpenGuard (r : Routine) where
  name : Name
  bound : Nat
  step : Nat
  shape : guardShape? r = some (name,bound,step)
  other : name ≠ r.name
  noRoutine : name ∉ InitialCatalog.routineNames
  noType : name ∉ InitialCatalog.catalogNames

def openGuard? (r : Routine) : Option (OpenGuard r) := do
  match shape : guardShape? r with
  | some (name,n,k) =>
    if valid : name ≠ r.name ∧ name ∉ InitialCatalog.routineNames ∧ name ∉ InitialCatalog.catalogNames then
      return ⟨name,n,k,shape,valid.1,valid.2.1,valid.2.2⟩
    none
  | none => none

def OpenGuard.report (w : OpenGuard r) := Json.mkObj [
  ("kind","guarded-callee"),("stage","function-invocation"),("callee",toJson w.name),
  ("above",toJson w.bound),("subtract",toJson w.step),("conditions",toJson absenceConditions),
  ("obligations",toJson ["Supply a NULL or integer-valued float8 argument. Only the branch above the threshold requires a self registry and complete callee absence."])]

end SQLean.PLpgSQL.SuppliedResolution
