import SQLean.CallContract.Json
import SQLean.PLpgSQL.RuntimeSQL
import SQLean.InitialCatalog.Types
import SQLean.InitialCatalog.Routines

/-! A chain of one-argument PL/pgSQL calls terminating in two context
reads and checked int4 arithmetic. Both the ordinary and protected first
read use PG_CONTEXT, independent of the contents of the exception stack. -/
namespace SQLean.PLpgSQL.StackCalls
open Advanced SelectContract
open Lean (Json toJson)

structure Frame where
  name : Name
  enter : String
  leave : String

structure Plan where
  callers : List Frame
  leaf : Name
  caught : Bool
  lastNotice : String

def localOK (x : Name) : Bool :=
  RuntimeSQL.simpleIdentifier x && !["found","sqlerrm","sqlstate"].contains x

def plain (s : String) : Bool :=
  s.utf8ByteSize ≤ 4096 && !s.contains '%' && !s.contains (Char.ofNat 0)

def signature (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.schema == some "public" && r.arguments == [⟨none,⟨.int,[]⟩,.input⟩] &&
    r.result == .scalar ⟨.int,[]⟩ && localOK r.name && !r.name.startsWith "pg_" &&
    !InitialCatalog.routineNames.contains r.name && !InitialCatalog.catalogNames.contains r.name

def wrapper (x target enter leave : String) : PLProgram :=
  .declared [.scalar {name := x,type := ⟨.int,[]⟩}]
    (.raiseMessage .notice enter [] (.assign x (.call [target] [.parameter (.numbered 1)])
      (.raiseMessage .notice leave [] (.returnValue (.column none x none) .done)))) .done

def frame? (r : Routine) (target : Name) : Option Frame := do
  let .plpgsql (.declared [.scalar d] (.raiseMessage _ a _ (.assign _ _ (.raiseMessage _ b _ _))) _) := r.body | none
  guard (localOK d.name && plain a && plain b && r.body == .plpgsql (wrapper d.name target a b))
  return ⟨r.name,a,b⟩

def contextRead (x : Name) (tail : PLProgram) : PLProgram :=
  .diagnostics false [(x,.context)] (.raiseMessage .notice "***%***" [.column none x none] tail)

def terminal (x msg : String) (protectedBy : Option Name) : PLProgram :=
  let d := PLDeclaration.scalar {name := x,type := ⟨.text,[]⟩}
  let tail := contextRead x (.raiseMessage .notice msg []
    (.returnValue (.binary .mul (.literal (.int 2)) (.parameter (.numbered 1))) .done))
  match protectedBy with
  | none => .declared [d] (contextRead x tail) .done
  | some y =>
    let num := PLDeclaration.scalar {name := y,type := ⟨.int,[]⟩,initializer := some (.literal (.int 5))}
    .declared [d,num]
      (.handled [] (.perform (.binary .div (.column none y none) (.literal (.int 0))) .done)
        (.last [.named "division_by_zero"] (contextRead x .done)) tail) .done

def leaf? (r : Routine) : Option Plan := do
  let .plpgsql (.declared (.scalar d::rest) block .done) := r.body | none
  let (flag,tail) ← match rest,block with
    | [],.diagnostics _ _ (.raiseMessage _ _ _ t) => some (none,t)
    | [.scalar num],.handled _ _ _ t => some (some num.name,t)
    | _,_ => none
  let .diagnostics _ _ (.raiseMessage _ _ _ (.raiseMessage _ msg _ _)) := tail | none
  guard (localOK d.name && flag.all (fun x => localOK x && x != d.name) && plain msg &&
    r.body == .plpgsql (terminal d.name msg flag))
  return ⟨[],r.name,flag.isSome,msg⟩

/-- Resolve each call to the very next public definition. Distinct
names, unary int4 signatures and stock name checks are enforced at entry. -/
def chain? : List Routine → Option Plan
  | [] => none
  | [r] => leaf? r
  | r::s::rs => do
    let f ← frame? r s.name
    let tail ← chain? (s::rs)
    return {tail with callers := f::tail.callers}

structure Input where
  plan : Plan
  value : Option Int

/-- The stack projection is intentionally separate from the signature
registry. Every definition is parsed and matched in invocation order. -/
def definitions? (r : Routine) (schema : String) : Option (List Json × List Routine) := do
  let j ← (Json.parse schema).toOption
  let state ← (j.getObjVal? "plpgsqlCallStack").toOption
  let args ← (j.getObjValAs? (List Json) "routineInvocationArguments").toOption
  guard (j == Json.mkObj [("tables",.arr #[]),("plpgsqlCallStack",state),("routineInvocationArguments",toJson args)])
  let some reg ← (CallContract.decodeRegistry (Json.mkObj [("routineRegistry",state)]).compress).toOption | none
  let defs := reg.definitions
  guard (reg.searchPath == ["pg_catalog","public"] && reg.dropConditions.isNone &&
    r.schema.all (· == "public") && defs.head? == some {r with schema := some "public"} &&
    2 ≤ defs.length && defs.length ≤ 8 && (defs.map Routine.name).Nodup)
  return (args,defs)

def decode? (r : Routine) (schema : String) : Option Input := do
  let ([raw],defs) ← definitions? r schema | none
  let x ← match raw with
    | .null => some none
    | .num ⟨n,0⟩ => if -2147483648 ≤ n && n < 2147483648 then some (some n) else none
    | _ => none
  guard (defs.all signature)
  return ⟨← chain? defs,x⟩

def overflow (x : Option Int) : Bool := x.any fun v => 2*v < -2147483648 || 2147483647 < 2*v

theorem fits_iff (x : Int) :
    overflow (some x) = false ↔ -1073741824 ≤ x ∧ x ≤ 1073741823 := by
  simp [overflow]
  omega

def exits (i : Input) : List String :=
  if overflow i.value then [] else i.plan.callers.reverse.map Frame.leave

theorem no_exits_on_failure (i : Input) (failed : overflow i.value = true) :
    exits i = [] := by simp [exits,failed]

structure Entry (r : Routine) (schema : String) where
  input : Input
  program : decode? r schema = some input

def check? (r : Routine) (schema : String) : Option (Entry r schema) :=
  match h : decode? r schema with
  | none => none
  | some i => some ⟨i,h⟩

def conditions := [
  "The supplied public definitions are installed in PostgreSQL 16.15. The search path, visible overloads, permissions and stock integer operations resolve every call as shown.",
  "No hooks, interrupts or resource failures intervene. Context text, line numbers and notice delivery are external."]

def Entry.issue (e : Entry r schema) : Option Diagnostic :=
  if overflow e.input.value then some ⟨"postgresql.22003","The final int4 multiplication overflows"⟩ else none

def Entry.report (e : Entry r schema) : Json :=
  let i := e.input
  let p := i.plan
  Json.mkObj [("stack",toJson (p.callers.map Frame.name ++ [p.leaf])),
    ("entered",toJson (p.callers.map Frame.enter)),("caughtDivisionByZero",toJson p.caught),
    ("contextReads",toJson 2),("lastNotice",toJson p.lastNotice),("returned",toJson (exits i)),
    ("value",if overflow i.value then .null else toJson (i.value.map (2 * ·)))]

end SQLean.PLpgSQL.StackCalls
