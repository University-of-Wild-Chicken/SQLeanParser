import SQLean.PLpgSQL.TemporaryPlan
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types

/-! The nested handler in test_conv retries one four-argument range
function after storing SQLERRM. Errors in the retry escape this handler.
A supplied callee observation is tied to the input bytes, encoding
arguments, flag and complete output descriptor. -/
namespace SQLean.PLpgSQL.ConversionRetry
open Advanced SelectContract
open Lean (Json toJson FromJson ToJson)

structure Plan where
  input : Name
  src : Name
  dst : Name
  result : Name
  errorAt : Name
  message : Name
  valid : Name
  callee : Name

def Plan.arguments (p : Plan) : List RoutineArgument :=
  [⟨some p.input,⟨.bytea,[]⟩,.input⟩,⟨some p.src,⟨.text,[]⟩,.input⟩,⟨some p.dst,⟨.text,[]⟩,.input⟩,
   ⟨some p.result,⟨.bytea,[]⟩,.output⟩,⟨some p.errorAt,⟨.bytea,[]⟩,.output⟩,⟨some p.message,⟨.text,[]⟩,.output⟩]

def ref (n : Name) := Advanced.Expr.column none n none

def Plan.run (p : Plan) (retry : Bool) (next : PLProgram) :=
  let f := Advanced.Expr.call [p.callee] [ref p.input,ref p.src,ref p.dst,.literal (.bool retry)]
  let q : Advanced.Query := {body := .select {items := [.all],source := some (.rangeFunction f none [] false false)}}
  PLProgram.intoRows q false [p.valid,p.result] next

def Plan.body (p : Plan) : PLProgram :=
  let first := p.run false (.assign p.errorAt .null (.assign p.message .null .done))
  let suffix := Advanced.Expr.call ["substr"] [ref p.input,.binary .add (ref p.valid) (.literal (.int 1))]
  let handler := PLProgram.assign p.message (ref "sqlerrm") (p.run true (.assign p.errorAt suffix .done))
  .declared [.scalar {name := p.valid,type := ⟨.int,[]⟩}]
    (.handled [] first (.last [.others] handler) (.returnVoid .done)) .done

def project? (r : Routine) : Option Plan := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.schema.all (· == "public") && r.result == .inferredOutput)
  let [a,b,c,d,e,m] ← r.arguments.mapM RoutineArgument.name | none
  let .plpgsql (.declared [.scalar v] (.handled [] (.intoRows q _ _ _) _ _) .done) := r.body | none
  let .select s := q.body | none
  let some (.rangeFunction (.call [f] _) _ _ _ _) := s.source | none
  let ns := [a,b,c,d,e,m,v.name]
  guard (ns.Nodup && (f::ns).all TemporaryPlan.nameOK && f != r.name &&
    !InitialCatalog.routineNames.contains f && !InitialCatalog.catalogNames.contains f)
  return ⟨a,b,c,d,e,m,v.name,f⟩

structure Open (r : Routine) where
  plan : Plan
  projected : project? r = some plan
  signature : (r.arguments == plan.arguments) = true
  block : (r.body == .plpgsql plan.body) = true

def certify (r : Routine) : Option (Open r) := do
  match parsed : project? r with
  | none => none
  | some p =>
    if h : (r.arguments == p.arguments) = true then
      if body : (r.body == .plpgsql p.body) = true then return ⟨p,parsed,h,body⟩
    none

structure Attempt where
  retry : Bool
  sqlstate : String
  message : Option String
  validLength : Option Nat
  output : Option (List Nat)
  deriving FromJson, ToJson

structure Trace where
  name : Name
  complete : Bool
  visibleType : Bool
  oid : Option Nat
  arguments : List Nat
  columns : List Nat
  attempts : List Attempt
  deriving FromJson, ToJson

structure Input where
  data : List Nat
  src : String
  dst : String
  trace : Trace

def bytesOK (xs : List Nat) : Bool := xs.length ≤ 4096 && xs.all (· ≤ 255)

def textOK (s : String) : Bool := s.utf8ByteSize ≤ 4096 && !s.contains (Char.ofNat 0)

def decode? (p : Plan) (j : Json) : Option Input := do
  let trace ← (j.getObjValAs? Trace "plpgsqlConversionAttempts").toOption
  let [raw,.str src,.str dst] ← (j.getObjValAs? (List Json) "routineInvocationArguments").toOption | none
  let data : List Nat ← (Lean.fromJson? raw).toOption
  guard (bytesOK data && textOK src && textOK dst && trace.name == p.callee &&
    trace.complete && !trace.visibleType && j == Json.mkObj [("tables",.arr #[]),
      ("routineInvocationArguments",toJson [raw,Json.str src,Json.str dst]),("plpgsqlConversionAttempts",toJson trace)])
  if let some id := trace.oid then
    guard (id > 0 && id < 4294967296 && trace.arguments == [17,25,25,16] && trace.columns == [23,17])
  else guard (trace.arguments.isEmpty && trace.columns.isEmpty && trace.attempts.isEmpty)
  return ⟨data,src,dst,trace⟩

structure Result where
  first : String
  state : String
  output : Option (List Nat)
  errorAt : Option (List Nat)
  message : Option String
  deriving ToJson, DecidableEq, BEq

def failed (a : Attempt) : Bool :=
  ["22021","22P05","P0001"].contains a.sqlstate && a.message.any textOK &&
    a.validLength.isNone && a.output.isNone

def success (a : Attempt) (n : Nat) : Bool :=
  a.sqlstate == "00000" && a.message.isNone && a.validLength.any (· ≤ n) && a.output.any bytesOK

def run (input : Input) : Option Result := do
  let n := input.data.length
  if input.trace.oid.isNone then return ⟨"42883","42883",none,none,none⟩
  match input.trace.attempts with
  | [a] =>
    guard (!a.retry && success a n)
    return ⟨"00000","00000",a.output,none,none⟩
  | [a,b] =>
    guard (!a.retry && failed a && b.retry)
    if failed b then return ⟨a.sqlstate,b.sqlstate,none,none,none⟩
    guard (success b n)
    let k ← b.validLength
    return ⟨a.sqlstate,"00000",b.output,some (input.data.drop k),a.message⟩
  | _ => none

theorem missing_retries (input : Input) (missing : input.trace.oid = none) :
    run input = some ⟨"42883","42883",none,none,none⟩ := by
  simp [run,missing]

theorem retry_suffix (data : List Nat) (valid : Nat) (bound : valid ≤ data.length) :
    (data.drop valid).length + valid = data.length := by
  rw [List.length_drop]
  omega

structure Entry (r : Routine) (j : Json) where
  program : Open r
  input : Input
  result : Result
  supplied : decode? program.plan j = some input
  observed : run input = some result

def check? (w : Open r) (j : Json) : Option (Entry r j) := do
  match supplied : decode? w.plan j with
  | none => none
  | some i =>
    match observed : run i with
    | none => none
    | some v => return ⟨w,i,v,supplied,observed⟩

def conditions := [
  "PostgreSQL 16.15 with unshadowed substr(bytea,int4), ordinary permissions, and no hooks or other errors. The supplied lookup covers all visible overloads and type conversions.",
  "When present, the single scalar record function produces exactly the observed call outcomes for these bytes, source and destination encodings, first with false then with true if reached. The conversion implementation is external."]

def Open.report (w : Open r) := Json.mkObj [
  ("kind","conversion-retry"),("stage","function-invocation"),("callee",toJson w.plan.callee),
  ("conditions",toJson conditions),
  ("obligations",toJson ["Supply the conversion input bytes, encoding names, lookup and reached conversion outcomes."])]

def Entry.issue (e : Entry r j) : Option Diagnostic :=
  if e.result.state == "00000" then none else
    some ⟨"postgresql." ++ e.result.state,"The second conversion call fails inside the handler"⟩

def Entry.report (e : Entry r j) := Json.mkObj [
  ("callee",toJson e.program.plan.callee),("oid",toJson e.input.trace.oid),("result",toJson e.result)]

end SQLean.PLpgSQL.ConversionRetry
