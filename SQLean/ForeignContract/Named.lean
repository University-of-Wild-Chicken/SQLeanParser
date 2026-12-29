import SQLean.ForeignContract.Checker
import SQLean.ConversionContract.Json
import SQLean.SchemaContract.Json

/-! Wrapper function binding against the session's closed pg_proc inventory.
Function identity is determined by exact input OIDs. Validator execution is
not inferred from a validator's declared signature. -/
namespace SQLean.ForeignContract.Named
open Advanced SelectContract

abbrev Catalog := ConversionContract.State
abbrev Namespaces := SchemaContract.Context

def aligned (s : State) (ns : Namespaces) (c : Catalog) :=
  ns.wellFormed && ConversionContract.legal c && ns.currentUser == s.actor &&
  ns.sessionUser == s.sessionUser && c.superuser == s.superuser && s.roles.all ns.roles.contains &&
  c.usableSchemas.all (fun n => ns.namespaces.any (·.name == n)) &&
  c.functions.all (fun f => ns.namespaces.any (·.name == f.schema))

inductive Issue where
  | wrapper (error : Error)
  | unknown
  | schema
  | absent
  | result

def diagnostic : Issue → Failure
  | .wrapper e => ForeignContract.failure e
  | .unknown => ForeignContract.failure .function
  | .schema => invalid "postgresql.3F000" "The wrapper function schema does not exist"
  | .absent => invalid "postgresql.42883" "No function has the required wrapper signature"
  | .result => invalid "postgresql.42809" "The handler must return fdw_handler"

/-- PostgreSQL 16 looks for handler() or validator(text[], oid).
A procedure sharing the requested identity does not denote a function. -/
def lookupFunction (ns : Namespaces) (c : Catalog) (validator : Bool)
    (path : List Name) : Except Issue (List Name) := do
  let (schemas,n) ← match path with
    | [n] => do
      -- Function lookup does not search temporary schemas for unqualified names.
      if c.searchPath.any (·.startsWith "pg_temp_") then throw .unknown
      pure (c.searchPath,n)
    | [schema,n] => do
      if schema == "pg_temp" then throw .unknown
      unless ns.namespaces.any (·.name == schema) do throw .schema
      unless c.usableSchemas.contains schema do throw .unknown
      pure ([schema],n)
    | _ => throw .unknown
  unless c.closedFunctions.contains n do throw .unknown
  let args := if validator then [1009,26] else []
  let some proc := schemas.findSome? (fun schema =>
      c.functions.find? (fun p => p.schema == schema && p.name == n && p.args == args))
    | throw .absent
  if proc.kind == "p" then throw .absent
  unless proc.kind == "f" do throw .unknown
  if !validator && proc.result != 3115 then throw .result
  if proc.setResult then throw .unknown
  return [proc.schema,proc.name]

abbrev Functions := Option (List Name) × Option (List Name)

def bind (ns : Namespaces) (c : Catalog) : List Bool → Functions → List ForeignFunction →
    Except Issue Functions
  | _,out,[] => .ok out
  | seen,out,f::fs => do
    if seen.contains f.validator then throw (.wrapper .conflict)
    let target ← f.function.mapM (lookupFunction ns c f.validator)
    let next := if f.validator then (out.1,target) else (target,out.2)
    bind ns c (f.validator::seen) next fs

def transition (s : State) (ns : Namespaces) (c : Catalog) : ForeignDDL → Except Issue State
  | .wrapper create name functions options => do
    let w ← (wrapperTarget s create name).mapError Issue.wrapper
    let (h,v) ← bind ns c [] (w.handler,w.validator) functions
    (installWrapper s create w h v (functions.any (·.validator)) options).mapError Issue.wrapper
  | _ => .error .unknown

def decode (source : String) : Except String (Option Namespaces × Option Catalog) := do
  return (← SchemaContract.decodeEnvironment source, ← ConversionContract.decode source)

structure Certificate (source : String) (state : Option State) (cmd : ForeignDDL) where
  before : State
  supplied : state = some before
  input : wellFormed before = true
  namespaces : Namespaces
  routines : Catalog
  suppliedCatalogs : decode source = .ok (some namespaces,some routines)
  catalogs : aligned before namespaces routines = true
  pending : ForeignContract.transition before cmd = .error .function
  after : State
  step : transition before namespaces routines cmd = .ok after
  output : wellFormed after = true

theorem Certificate.disjoint (bound : Certificate source state cmd)
    (plain : ForeignContract.Certificate state cmd) : False := by
  have same := Option.some.inj (plain.supplied.symm.trans bound.supplied)
  have h := plain.step
  rw [same,bound.pending] at h
  contradiction

theorem excludes (catalogs : decode source = .ok (some ns,some c))
    (bad : transition s ns c cmd = .error reason)
    (cert : Certificate source (some s) cmd) : False := by
  have same := Except.ok.inj (catalogs.symm.trans cert.suppliedCatalogs)
  have inputs : (s,ns,c) = (cert.before,cert.namespaces,cert.routines) :=
    Prod.ext (Option.some.inj cert.supplied) (Prod.ext
      (Option.some.inj (congrArg Prod.fst same)) (Option.some.inj (congrArg Prod.snd same)))
  have eq := congrArg (fun t : State × Namespaces × Catalog => transition t.1 t.2.1 t.2.2 cmd) inputs
  have impossible := bad.symm.trans (eq.trans cert.step)
  contradiction

inductive Decision (source : String) (state : Option State) (cmd : ForeignDDL) where
  | plain (proof : ForeignContract.Certificate state cmd)
  | named (proof : Certificate source state cmd)

def Decision.before : Decision source state cmd → State
  | .plain p => p.before | .named p => p.before

def Decision.after : Decision source state cmd → State
  | .plain p => p.after | .named p => p.after

/-- Refine only the named-function coverage gap. Privileges, lookup of
the wrapper itself and earlier duplicate clauses keep their priority. -/
def choose (source : String) (state : Option State) (cmd : ForeignDDL) (fuel : Nat) :
    Except Failure (Decision source state cmd) := do
  match ForeignContract.check state cmd fuel with
  | .ok cert => return .plain cert
  | .error (.unsupported d) =>
    let gap := Failure.unsupported d
    unless d.code == "foreign.function" do throw gap
    match hs : state, env : decode source with
    | some s,.ok (some ns,some c) =>
      if valid : wellFormed s = true then
        if same : aligned s ns c = true then
          match pending : ForeignContract.transition s cmd with
          | .error .function =>
            match step : transition s ns c cmd with
            | .error issue => throw (diagnostic issue)
            | .ok out =>
              if ok : wellFormed out = true then
                return .named ⟨s,hs,valid,ns,c,env,same,pending,out,step,ok⟩
              else throw gap
          | _ => throw gap
        else throw gap
      else throw gap
    | _,_ => throw gap
  | .error error => throw error

end SQLean.ForeignContract.Named
