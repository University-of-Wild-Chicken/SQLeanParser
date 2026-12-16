import SQLean.PLpgSQL.RuntimeSQL
import SQLean.RoutineContract.Checker
import SQLean.RoutineContract.ReadOnly

/-! Resolve RAISE USING at entry to a PL/pgSQL routine. The first command
sees the supplied arguments without intervening writes or declarations.
The exception raised by a well-formed RAISE is distinct from a failure
while building its diagnostics. -/
namespace SQLean.PLpgSQL.RaiseInvocation
open Advanced SelectContract

abbrev Inputs := List (Option String)
abbrev Fields := List (PLRaiseOption × Advanced.Expr)

private def text? : Lean.Json → Option (Option String)
  | .null => some none
  | .str s => if s.toList.contains '\u0000' then none else some (some s)
  | _ => none

def decode (schema : String) : Option Inputs := do
  let doc ← (Lean.Json.parse schema).toOption
  let values ← (doc.getObjVal? "routineInvocationArguments" >>= Lean.Json.getArr?).toOption
  let args ← values.toList.mapM text?
  let flags ← (RoutineContract.ReadOnly.decode schema args.length).toOption
  guard (flags.all (· == args.map Option.isNone))
  return args

private def parameter? (r : Routine) : Advanced.Expr → Option Nat
  | .parameter (.numbered n) => if n > 0 then some (n-1) else none
  | .column q n none => do
    guard (q.all (· == r.name))
    let [(_,i)] := r.arguments.zipIdx.filter (fun (a,_) => a.name == some n) | none
    return i
  | _ => none

private def operand (r : Routine) (args : Inputs) : Advanced.Expr → Option Advanced.Expr
  | e@(.literal (.text _)) | e@(.literal (.int _)) | e@(.null) => some e
  | e => do
    let i ← parameter? r e
    let value ← args[i]?
    return match value with | none => .null | some s => .literal (.text s)

structure Bound where
  severity : PLSeverity
  options : Fields
  rest : PLProgram

def specialize (r : Routine) (args : Inputs) : Option Bound := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.writtenTypes.isEmpty && args.length == r.arguments.length && !args.isEmpty)
  guard (r.arguments.all fun a => a.mode == .input && a.type == ⟨.text,[]⟩ &&
    a.name.all (fun n => RuntimeSQL.simpleIdentifier n && n != "found"))
  let .plpgsql (.raiseStructured severity .optionsOnly options rest) := r.body | none
  guard (options.any fun (_,e) => (parameter? r e).isSome)
  let resolved ← options.mapM fun (k,e) => do return (k, ← operand r args e)
  return ⟨severity, resolved, rest⟩

def Bound.routine (site : Bound) (r : Routine) : Routine :=
  {r with body := .plpgsql (.raiseStructured site.severity .optionsOnly site.options site.rest)}

inductive Issue where
  | nullField | duplicate | unknown
  deriving DecidableEq, Repr

def Issue.reason : Issue → String
  | .nullField => "plpgsql_raise_null"
  | .duplicate => "plpgsql_raise_conflict"
  | .unknown => "plpgsql_condition"

def Issue.diagnostic : Issue → Diagnostic
  | .nullField => ⟨"postgresql.22004","RAISE statement option cannot be null"⟩
  | .duplicate => ⟨"postgresql.42601","RAISE option already specified"⟩
  | .unknown => ⟨"postgresql.42704","Unrecognized exception condition in RAISE"⟩

def nullValue : Advanced.Expr → Bool
  | .null => true
  | _ => false

/-- PostgreSQL evaluates each field before checking for duplicates.
ERRCODE zero leaves the error code unset, so a subsequent code can replace it. -/
def failure? : List PLRaiseOption → Fields → Option Issue
  | _, [] => none
  | seen, (key, value) :: rest =>
    if nullValue value then some .nullField
    else if seen.contains key then some .duplicate
    else if key == .errcode && (optionCode? value).isNone then some .unknown
    else failure? (nextRaiseOptions seen key value) rest

theorem null_before_conflict (seen : List PLRaiseOption) (key : PLRaiseOption) (rest : Fields) :
    failure? seen ((key,.null) :: rest) = some .nullField := by
  rw [failure?]
  rfl

theorem zero_code_not_reserved (v : Advanced.Expr) (code : optionCode? v = some "00000")
    (present : nullValue v = false) (rest : Fields) :
    failure? [] ((.errcode,v) :: rest) = failure? [] rest := by
  simp [failure?, code, present, nextRaiseOptions]
  rfl

inductive Decision (p : Profile) (cat : Catalog) (ctx : Caller) (r : Routine) (site : Bound) :
    Option Issue → Prop where
  | typed (clean : failure? [] site.options = none)
      (valid : RoutineContract.Certificate p cat (site.routine r) ctx) : Decision p cat ctx r site none
  | failed (first : failure? [] site.options = some issue) : Decision p cat ctx r site (some issue)

theorem exclusive (ok : Decision p cat ctx r site none) :
    ¬ Decision p cat ctx r site (some issue) := by
  intro bad
  cases ok with
  | typed clean _ => cases bad with
    | failed first => simp_all

structure Certificate (p : Profile) (cat : Catalog) (ctx : Caller) (r : Routine) (schema : String) where
  args : Inputs
  supplied : decode schema = some args
  site : Bound
  entry : specialize r args = some site
  issue : Option Issue
  proof : Decision p cat ctx r site issue

def check? (p : Profile) (cat : Catalog) (ctx : Caller) (r : Routine) (schema : String) (fuel : Nat) :
    Option (Certificate p cat ctx r schema) := do
  match supplied : decode schema with
  | none => none
  | some args =>
    match entry : specialize r args with
    | none => none
    | some site =>
      let checked := RoutineContract.check p cat (site.routine r) fuel ctx
      match first : failure? [] site.options with
      | none =>
        let proof ← checked.toOption
        return ⟨args,supplied,site,entry,none,.typed first proof.down⟩
      | some issue =>
        let .error (.invalid d) := checked | none
        guard (d.code == issue.reason)
        return ⟨args,supplied,site,entry,some issue,.failed first⟩

end SQLean.PLpgSQL.RaiseInvocation
