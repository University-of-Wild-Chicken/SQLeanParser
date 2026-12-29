import SQLean.CallableDefinitionContract.Checker
import SQLean.InitialCatalog.Callable

/-! Conditional registrations over a projected callable catalog. Each
projection specifies all support rows, including the actual polymorphic
pseudo-OIDs used during creation. It can be fed straight back to the
ordinary CREATE OPERATOR and CREATE AGGREGATE checker. -/
namespace SQLean.CallableDefinitionContract.Actions
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-callable-actions-v0.1"

def conditions := [
  "Supply the indicated PostgreSQL 16.15 callableDefinitionState projection, complete for the referenced type and support names and exact target and linked operator signatures. Use pg_catalog then public, default privileges, superuser and stock types, casts and routines. Referenced application namespaces exist.",
  "Unpinned types are ordinary standalone composite types with their array companions. Unpinned functions are existing ordinary scalar functions with exactly the stated arguments, result, privileges and strictness. No defaults, competing overloads or variadic expansion.",
  "The target and any non-self companion signatures are vacant, including for OR REPLACE. Use the indicated fresh OID slots and consistently rename symbolic application OIDs. No hooks or concurrent DDL. Function bodies, future calls, runtime values and planner behavior are separate."]

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return obj.get? "tables" == some (Json.arr #[]) &&
    obj.toList.all fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[])

private def stock := InitialCatalog.Callable.initial

private def estimatorRows : List Proc := [
  ⟨103,"pg_catalog","scalarltsel",[2281,26,2281,23],701,"f",false,"s",true,true,true⟩,
  ⟨104,"pg_catalog","scalargtsel",[2281,26,2281,23],701,"f",false,"s",true,true,true⟩,
  ⟨1302,"pg_catalog","contsel",[2281,26,2281,23],701,"f",false,"s",true,true,true⟩,
  ⟨1303,"pg_catalog","contjoinsel",[2281,26,2281,21,2281],701,"f",false,"s",true,true,true⟩]

private def applicationName (n : Name) : Bool :=
  ConversionContract.nameOk n && !n.startsWith "pg_" && !n.startsWith "_"

private def identifier (o : DefinitionOption) : Option OpMemberRef := do
  guard (o.value.any fun v => v matches .name _ | .keyword _ | .typed (.modified _ _ []))
  (refOption stock o).toOption

/-- Slots for unpinned composite and associated array types are disjoint
from function slots and reserved successor OIDs. No composite layout or
value is read by this rule. -/
private def inputs (r : OpMemberRef) (opts : List DefinitionOption)
    (args : List RoutineTargetArg) : Option State := do
  let target := r.schema.getD "public"
  guard (ConversionContract.nameOk r.name && (target == "public" ||
    (InitialCatalog.unknownSchema target && applicationName target)))
  let spaces := ["pg_catalog","public",target].eraseDups
  let mut refs ← args.mapM fun a => (dataName stock a.type).toOption
  for o in opts do
    if ["leftarg","rightarg","stype","basetype"].contains o.name then
      if o.name == "basetype" && (BaseTypeContract.text o).toOption.any (·.toLower == "any") then
        continue
      guard (o.value.any fun v => v matches .typed (.named _) | .name _ | .keyword _)
      refs := (← (refOption stock o).toOption) :: refs
  let mut ts := stock.objects.catalog.types
  for ref in refs do
    guard (ref.schema.all spaces.contains)
    if InitialCatalog.catalogNames.contains ref.name then
      guard (ref.schema.all (· == "pg_catalog") && ts.any (·.name == ref.name))
      continue
    let ns := ref.schema.getD "public"
    guard (ns != "pg_catalog" && applicationName ref.name && ref.name.utf8ByteSize < 63)
    if ts.any (fun t => t.name == ref.name && t.schema == ns) then continue
    let id := 18000 + ts.length
    ts := ts ++ [⟨id,ns,ref.name,"c",true,true,true,false,some (id+1),false,-1,false,"d"⟩,
      ⟨id+1,ns,"_" ++ ref.name,"b",true,true,true,false,none,true,-1,false,"d"⟩]
  let typeNames := refs.map (·.name)
  let c := {stock.objects.catalog with
    types := ts, closedTypes := typeNames.eraseDups, usableSchemas := spaces}
  return {stock with
    schemas := spaces, createSchemas := spaces,
    objects := {stock.objects with catalog := c, ownedSchemas := spaces}}

structure Request where
  source : OpMemberRef
  args : List Nat
  result : Nat

private def demands (r : OpMemberRef) (s : State) (decl : AggregateDeclaration)
    (opts : List DefinitionOption) : Option (List Request) := do
  let steps ← identifier (← get opts "sfunc")
  guard ((get opts "stype").isSome)
  match aggregateArgs s r decl opts with
  | .error (.sql "42P13") => return []  -- failure before any support lookup
  | .error _ => none
  | .ok (_,sig,st,_) =>
    let args := sig.types.map (·.oid)
    guard (args.length < 100 && sig.kind == "n" && sig.variadic == 0 &&
      (st.oid != 2281 || (get opts "initcond").isNone) &&
      (st.kind != "p" || [2277,2281,2283].contains st.oid))
    let mut requests := [Request.mk steps (st.oid :: args) st.oid]
    if let some o := get opts "finalfunc" then
      requests := requests ++ [⟨← identifier o,[st.oid],st.oid⟩]
    if let some o := get opts "combinefunc" then
      guard (st.kind != "p")
      requests := requests ++ [⟨← identifier o,[st.oid,st.oid],st.oid⟩]
    return requests

private def implementation (s : State) (opts : List DefinitionOption) :
    Option (List Request × List Name) := do
  let fields := opts.filter fun o => ["function","procedure"].contains o.name
  let [field] := fields | none
  let _ ← identifier field
  match operandProperties s opts with
  | .error (.sql "42P13") => return ([],[])
  | .error _ => none
  | .ok props =>
    let args := (if props.left == 0 then [] else [props.left]) ++ [props.right]
    guard (args.all fun n => s.objects.catalog.types.any fun t => t.oid == n && t.kind != "p")
    let mut rs := [Request.mk props.implementation args 16]
    let mut links := []
    for o in opts do
      if o.name == "restrict" || o.name == "join" then
        let fn ← identifier o
        guard (InitialCatalog.routineNames.contains fn.name)
        rs := rs ++ [⟨fn,if o.name == "join" then [2281,26,2281,21,2281] else [2281,26,2281,23],701⟩]
      if o.name == "negator" || o.name == "commutator" then
        guard (o.value.any fun v => v matches .operator _)
        let n ← (refOption s o).toOption
        guard (validOperator n.name && n.schema.all (· == "public") &&
          (n.schema.isSome || !InitialCatalog.Callable.stockOperator n.name || args.any (· ≥ 18000)))
        links := n.name :: links
    return (rs,links)

/-- Existing names never receive a guessed overload. A new requirement
for a non-system helper specifies an exact ordinary, non-strict function.
Its result preserves an aggregate's state or supplies an operator predicate.
Any different result or argument signature is a different projection. -/
private def functions (s : State) (requests : List Request) : Option (List Proc) := do
  let system := stock.objects.catalog.functions ++ estimatorRows
  let mut fs := []
  for req in requests do
    let n := req.source.name
    if InitialCatalog.routineNames.contains n then
      guard (req.source.schema.all (· == "pg_catalog"))
      let known := system.filter (·.name == n)
      guard (!known.isEmpty)
      fs := fs ++ known
    else
      let ns := req.source.schema.getD "public"
      guard (applicationName n && ns != "pg_catalog" && s.schemas.contains ns &&
        !req.args.any (fun a => [2276,2281].contains a))
      let row : Proc := ⟨17000 + fs.length,ns,n,req.args,req.result,"f",false,"i",true,true,false⟩
      if !fs.any (fun p => p.schema == ns && p.name == n && p.args == req.args) then
        fs := fs ++ [row]
  return fs.eraseDups

private def project (s : State) (requested : List Request) (targets links : List Name) : Option State := do
  let fs ← functions s requested
  guard (targets.all fun n => !InitialCatalog.routineNames.contains n && !fs.any (·.name == n))
  let needed := requested.flatMap fun rq => rq.result :: rq.args
  let ids := needed ++ fs.flatMap fun p => p.result :: p.args
  let ts := s.objects.catalog.types
  let mentioned := ts.filter (fun t => s.objects.catalog.closedTypes.contains t.name)
  let companions := mentioned.filterMap (·.arrayOid)
  let ts := ts.filter fun t => mentioned.contains t || companions.contains t.oid || ids.contains t.oid
  let c := {s.objects.catalog with
    types := ts, closedTypes := (ts.map (·.name)).eraseDups,
    functions := fs, closedFunctions := (targets ++ fs.map (·.name)).eraseDups}
  let strict := stock.strictFunctions ++ estimatorRows.map (·.oid)
  return {s with
    objects := {s.objects with catalog := c, closedOperators := links.eraseDups},
    strictFunctions := strict.filter (fun n => fs.any (·.oid == n)),
    variadicFunctions := stock.variadicFunctions.filter (fun p => fs.any (·.oid == p.1))}

def prepare : CallableDefinition → Option State
  | .aggregate _ path decl raw => do
    let r ← (names stock path).toOption
    let opts := aggregateOptions raw
    guard (path.length ≤ 2 && (opts.map (·.name)).Nodup && opts.all fun o =>
      o.value.isSome && ["sfunc","stype","basetype","initcond","finalfunc","combinefunc","parallel","sspace"].contains o.name)
    if let some o := get opts "sspace" then
      let some (.numeric n) := o.value | none
      guard (n.toNat?.any (· < 2147483648))
    if let some o := get opts "initcond" then
      guard (o.value.any fun v => match v with
        | .string s | .numeric s => s.length ≤ 128
        | _ => false)
    if let some o := get opts "parallel" then
      guard (o.value.any fun v => v matches .name [_] | .keyword _)
      let mode ← (BaseTypeContract.text o).toOption
      guard (mode == mode.toLower)
    let args ← match decl with
      | .legacy => pure []
      | .arguments direct none => do
        guard ((get opts "basetype").isNone && direct.all fun a =>
          (a.mode == .unspecified || a.mode == .input) && a.name.all ConversionContract.nameOk)
        pure direct
      | _ => none
    let s ← inputs r opts args
    let requests ← demands r s decl opts
    project s requests [r.name] []
  | .operator path opts => do
    let r ← (names stock path).toOption
    guard (path.length ≤ 2 && validOperator r.name && (opts.map (·.name)).Nodup && opts.all fun o =>
      (["function","procedure","leftarg","rightarg","commutator","negator","restrict","join"].contains o.name &&
       o.value.isSome) || (["hashes","merges","sort1","sort2","ltcmp","gtcmp"].contains o.name && o.value.isNone))
    let s ← inputs r opts []
    let (requested,links) ← implementation s opts
    project s requested [] (r.name :: links)

/-- The generic state-machine judgment has a single successor. The reverse
direction is useful for refutations, including failures before lookup. -/
def step (s : State) : CallableDefinition → Result State
  | .operator path opts => do operator s (← names s path) opts
  | .aggregate repl path decl opts => do aggregate s repl (← names s path) decl opts

theorem step_iff {s cmd out} : step s cmd = .ok out ↔ Transition s cmd out := by
  constructor
  · intro act
    cases cmd with
    | operator path opts =>
      cases name : names s path with
      | error e => simp [step,name,Bind.bind,Except.bind] at act
      | ok obj => exact .operator name (by simpa [step,name,Bind.bind,Except.bind] using act)
    | aggregate repl path decl opts =>
      cases name : names s path with
      | error e => simp [step,name,Bind.bind,Except.bind] at act
      | ok obj => exact .aggregate name (by simpa [step,name,Bind.bind,Except.bind] using act)
  · intro proof
    cases proof with
    | operator name act => simpa [step,name,Bind.bind,Except.bind] using act
    | aggregate name act => simpa [step,name,Bind.bind,Except.bind] using act

inductive Decision (s : State) (cmd : CallableDefinition) where
  | accepted (after : State) (transition : Transition s cmd after) (coherent : legal after = true)
  | rejected (code : String) (failed : step s cmd = .error (.sql code))

structure Certificate (env : String) (cmd : CallableDefinition) where
  bare : compact env = true
  before : State
  projected : prepare cmd = some before
  coherent : legal before = true
  decision : Decision before cmd

def Certificate.issue (c : Certificate env cmd) : Option String :=
  match c.decision with
  | .accepted .. => none
  | .rejected code _ => some code

theorem unique {s cmd a b} (h : Transition s cmd a) (k : Transition s cmd b) : a = b :=
  Except.ok.inj ((step_iff.mpr h).symm.trans (step_iff.mpr k))

theorem no_success {s cmd code} (bad : step s cmd = .error (.sql code)) {out} :
    ¬ Transition s cmd out := by
  intro ok
  rw [step_iff.mpr ok] at bad
  contradiction

def Decision.output : Decision s cmd → Option State
  | .accepted after .. => some after
  | .rejected .. => none

theorem Decision.effect (d : Decision s cmd) :
    d.output = some after ↔ Transition s cmd after := by
  cases d with
  | accepted next act _ =>
    simp only [output,Option.some.injEq]
    exact ⟨fun h => h ▸ act, fun other => unique act other⟩
  | rejected _ bad => exact iff_of_false (by simp [output]) (no_success bad)

/-- Supplying exactly the specified projection yields an ordinary catalog
certificate iff the conditional decision succeeds. No external caller
needs to trust a second, permissive support-function resolution rule. -/
theorem Certificate.exact (c : Certificate env cmd) :
    Nonempty (CallableDefinitionContract.Certificate (some c.before) cmd) ↔ c.issue = none := by
  unfold issue
  cases c.decision with
  | accepted after act ok => exact iff_of_true ⟨⟨c.before,rfl,c.coherent,after,act,ok⟩⟩ rfl
  | rejected code bad =>
    refine iff_of_false ?_ (by simp)
    rintro ⟨⟨before,eq,_,out,act,_⟩⟩
    cases Option.some.inj eq
    exact no_success bad act

def check? (env : String) (cmd : CallableDefinition) : Option (Certificate env cmd) := do
  if bare : compact env then
    match projected : prepare cmd with
    | none => none
    | some s =>
      if coherent : legal s then
        match h : step s cmd with
        | .error (.sql code) =>
          guard (["42P13","42601","42804"].contains code)
          return ⟨bare,s,projected,coherent,.rejected code h⟩
        | .ok after =>
          if good : legal after then
            return ⟨bare,s,projected,coherent,.accepted after (step_iff.mp h) good⟩
          else none
        | _ => none
      else none
  else none

def Certificate.json (c : Certificate env cmd) : Json :=
  let effect := match c.decision.output with
    | none => Json.null
    | some after => Json.mkObj [
      ("operators",toJson after.objects.operators),("aggregates",toJson after.objects.aggregates),
      ("routines",toJson (after.objects.catalog.functions.filter (·.kind == "a"))),
      ("aggregateRows",toJson after.aggregateRows),("dependencies",toJson (changedDependencies c.before after))]
  Json.mkObj [("kind","callable-registration"),("resolution","conditional"),
    ("status",if c.issue.isSome then "invalid" else "valid"),
    ("callableDefinitionState",toJson c.before),("effect",effect),("conditions",toJson conditions)]

end SQLean.CallableDefinitionContract.Actions
