import SQLean.OperatorObjectContract.Spec
import SQLean.BaseTypeContract.Spec

namespace SQLean.CallableDefinitionContract
open Advanced
abbrev Issue := BaseTypeContract.Issue
abbrev Result := BaseTypeContract.Result
abbrev need := BaseTypeContract.need
abbrev covered := BaseTypeContract.covered
abbrev Proc := ConversionContract.Proc
abbrev Ty := ConversionContract.TypeEntry
abbrev Op := OperatorObjectContract.Row

def profileName := "sqlean-pg16-aggregate-operator-creation-v0.1"

structure AggregateRow where
  oid : Nat
  stateType : Nat
  trans : Nat
  finalFn : Nat
  combine : Nat
  space : Int
  initial : Option String
  finalExtra : Bool
  finalModify : String
  parallel : String
  variadic : Nat
  argumentNames : List (Option Name)
  deriving Repr, BEq, Inhabited

structure State where
  objects : OperatorObjectContract.State
  database : Name
  schemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  /-- All registered scalar support functions' strictness in this snapshot. -/
  strictFunctions : List Nat
  variadicFunctions : List (Nat × Nat)
  /-- Existing non-identity binary coercions of operand types. -/
  binaryCoercions : List (Nat × Nat)
  /-- Fresh pg_proc and pg_operator OIDs in PostgreSQL transaction allocation order. -/
  freshOids : List Nat
  stockRoutineAcl : Bool
  aggregateRows : List AggregateRow
  deriving Repr, BEq, Inhabited

def legal (s : State) := OperatorObjectContract.legal s.objects && (s.aggregateRows.map (·.oid)).Nodup &&
  s.aggregateRows.all (fun a => s.objects.aggregates.any (·.oid == a.oid)) &&
  s.schemas.Nodup && s.schemas.all ConversionContract.nameOk && s.creationSchema.all s.schemas.contains &&
  s.createSchemas.all s.schemas.contains && s.objects.catalog.usableSchemas.all s.schemas.contains &&
  s.freshOids.Nodup && s.freshOids.all (fun oid => oid ≥ 16384 && ConversionContract.oidOk oid &&
    !(s.objects.catalog.functions.any (·.oid == oid) || s.objects.operators.any (·.oid == oid)))

def names (s : State) : List Name → Result OpMemberRef
  | [n] => pure ⟨none,n⟩
  | [ns,n] => pure ⟨some ns,n⟩
  | [db,ns,n] => do need (db == s.database) "0A000"; return ⟨some ns,n⟩
  | _ => throw (.sql "42601")

def namespaceName (s : State) (r : OpMemberRef) : Result Name := do
  let some n := r.schema <|> s.creationSchema | throw (.sql "3F000")
  covered ((n != "pg_temp" || s.schemas.contains "pg_temp") && !n.startsWith "pg_temp_") "temporary namespace"
  need (s.schemas.contains n) "3F000"
  return n

def creation (s : State) (r : OpMemberRef) : Result Name := do
  let n ← namespaceName s r
  need (s.objects.catalog.superuser || s.createSchemas.contains n) "42501"
  return n

def accessible (s : State) (r : OpMemberRef) : Result Unit := do
  if let some ns := r.schema then
    covered (ns != "pg_temp") "temporary namespace"
    need (s.schemas.contains ns) "3F000"
    need (s.objects.catalog.superuser || s.objects.catalog.usableSchemas.contains ns) "42501"

def dataName (s : State) (t : RoutineTargetType) : Result OpMemberRef := do
  let d ← match t with
    | .named n => pure n
    | .modified n _ [] => pure n
    | _ => throw (.outside "column or cross-database type spelling")
  let some (ns,n) := ConversionContract.typeName d.base.name.scalarBase | throw (.outside "support type name")
  names s (ns.toList ++ [n])

def ref (s : State) (v : DefinitionValue) : Result OpMemberRef := do
  match v with
  | .typed t => dataName s t
  | .operator path => names s path
  | _ => names s (← BaseTypeContract.asNames v)

def requireValue (o : DefinitionOption) : Result DefinitionValue := do
  let some v := o.value | throw (.sql "42601")
  return v

def refOption (s : State) (o : DefinitionOption) := do ref s (← requireValue o)

def typeByName (s : State) (r : OpMemberRef) : Result Ty := do
  accessible s r
  covered (s.objects.catalog.closedTypes.contains r.name) "complete type name"
  let some t := (r.schema.map List.singleton |>.getD s.objects.catalog.searchPath).findSome?
      fun ns => s.objects.catalog.types.find? fun t => t.schema == ns && t.name == r.name
    | throw (.sql "42704")
  need t.defined "42704"
  return t

def writtenType (s : State) (t : RoutineTargetType) (setofCode : String) : Result Ty := do
  let n ← match t with
    | .named n => pure n
    | _ => throw (.outside "type modifier or column-anchored argument")
  need (!n.setOf) setofCode
  let ty ← typeByName s (← dataName s t)
  covered n.base.modifierValues.isEmpty "type modifiers and type input routines"
  if !n.lookupType.name.isArray then return ty
  let some id := ty.arrayOid | throw (.outside "array type resolution")
  let some a := s.objects.catalog.types.find? (·.oid == id) | throw (.outside "array type row")
  return a

def typeOption (s : State) (o : DefinitionOption) : Result Ty := do
  match ← requireValue o with
  | .typed t => writtenType s t "42P13"
  | .operator .. | .numeric _ => throw (.sql "42601")
  | v => typeByName s (← ref s v)

def visibleFn (s : State) (r : OpMemberRef) (args : List Nat) (aggregateLookup := false) : Result Proc := do
  accessible s r
  covered (s.objects.catalog.closedFunctions.contains r.name) "complete function overloads"
  let some p := OperatorObjectContract.procRow s.objects r args | do
    if aggregateLookup then
      let path := r.schema.map List.singleton |>.getD s.objects.catalog.searchPath
      covered (!s.objects.catalog.functions.any (fun q => q.name == r.name && path.contains q.schema))
        "non-exact aggregate support-function overload resolution"
    throw (.sql "42883")
  covered (p.kind == "f" && !p.setResult) "ordinary scalar support function"
  need p.executable "42501"
  return p

def allocate (s : State) : Result (Nat × State) := do
  let n :: rest := s.freshOids | throw (.outside "reserved fresh object OID")
  return (n,{s with freshOids := rest})

def get (xs : List DefinitionOption) (key : Name) := xs.reverse.find? (·.name == key)
def optText (xs : List DefinitionOption) (key : Name) : Result (Option String) :=
  (get xs key).mapM BaseTypeContract.text

structure OperatorProperties where
  implementation : OpMemberRef
  left : Nat
  right : Nat
  deriving Repr, BEq, Inhabited

/-- PostgreSQL accepts FUNCTION and its legacy spelling PROCEDURE. It
validates every occurrence and uses the last qualified function name. -/
def implementationOption (opts : List DefinitionOption) :=
  opts.reverse.find? fun o => ["function","procedure"].contains o.name

private def operands (s : State) (opts : List DefinitionOption) :
    Result (Option DefinitionOption × Option DefinitionOption) := do
  let mut left : Option DefinitionOption := none
  let mut right : Option DefinitionOption := none
  for o in opts do
    if ["leftarg","rightarg"].contains o.name then
      let val ← requireValue o
      if let .typed (.named t) := val then need (!t.setOf) "42P13"
      if o.name == "leftarg" then left := some o else right := some o
    if ["function","procedure"].contains o.name then
      let _ ← refOption s o
      pure ()
  return (left,right)

def operandProperties (s : State) (opts : List DefinitionOption) : Result OperatorProperties := do
  let (left,right) ← operands s opts
  let some opt := implementationOption opts | throw (.sql "42P13")
  let f ← refOption s opt
  let l ← left.mapM (typeOption s)
  let some r ← right.mapM (typeOption s) | throw (.sql "42P13")
  need (l.all (·.usage) && r.usage) "42501"
  return ⟨f,(l.map (·.oid)).getD 0,r.oid⟩

def validOperator (n : Name) := n.utf8ByteSize < 64 && !n.isEmpty && n != "!=" &&
  n.toList.all (fun c => "~!@#^&|`?+-*/%<>=".toList.contains c) && !n.contains "/*" && !n.contains "--" &&
  (n.length == 1 || (!n.endsWith "+" && !n.endsWith "-") || n.toList.any (fun c => "~!@#^&|`?%".toList.contains c))

def estimator (s : State) (join : Bool) (r : OpMemberRef) : Result Nat := do
  accessible s r
  covered (s.objects.catalog.closedFunctions.contains r.name) "complete estimator procedures"
  let out := OperatorObjectContract.estimatorCandidates s.objects join r
  let [p] := out | throw (.sql (if out.isEmpty then "42883" else "42725"))
  need (p.result == 701) "42P17"
  if p.oid ≥ 10000 then need s.objects.catalog.superuser "42501"
  need p.executable "42501"
  return p.oid

def updateOp (s : State) (o : Op) : State := {s with objects := {s.objects with
    operators := if s.objects.operators.any (·.oid == o.oid) then
      s.objects.operators.map fun old => if old.oid == o.oid then o else old else s.objects.operators ++ [o]}}

def emptyOp (oid : Nat) (ns n : Name) (l r : Nat) : Op :=
  ⟨oid,ns,n,l,r,0,0,0,0,0,0,false,false,true,false,false⟩

/-- A missing named commutator or negator first creates an operator shell.
A self-commutator is filled once the main OID is known. -/
def link (s : State) (option : Option DefinitionOption) (comm : Bool) (owner : OpMemberRef)
    (ns : Name) (l r : Nat) : Result (Nat × Bool × State) := do
  let some o := option | return (0,false,s)
  let other ← refOption s o
  accessible s other
  covered (s.objects.closedOperators.contains other.name) "closed linked operator name"
  let args := if comm then (r,l) else (l,r)
  if let some op := OperatorObjectContract.operatorRow s.objects other args then
    need (s.objects.catalog.superuser || op.owned) "42501"
    return (op.oid,false,s)
  let space ← namespaceName s other
  if other.name == owner.name && space == ns && args == (l,r) then
    need comm "42P13"
    return (0,true,s)
  let _ ← creation s other
  need (validOperator other.name) "42602"
  let (oid,next) ← allocate s
  return (oid,false,updateOp next (emptyOp oid space other.name args.1 args.2))

private def flags (opts : List DefinitionOption) : Result (Bool × Bool) := do
  let mut merge := false
  let mut hash := false
  for o in opts do
    if o.name == "merges" then merge ← BaseTypeContract.asBoolean o
    if o.name == "hashes" then hash ← BaseTypeContract.asBoolean o
    if ["sort1","sort2","ltcmp","gtcmp"].contains o.name then merge := true
  return (merge,hash)

def operator (s : State) (r : OpMemberRef) (opts : List DefinitionOption) : Result State := do
  let ns ← creation s r
  let (merge,hash) ← flags opts
  let props ← operandProperties s opts
  let l := props.left
  let right := props.right
  let impl ← visibleFn s props.implementation (if l == 0 then [right] else [l,right])
  let some result := s.objects.catalog.types.find? (·.oid == impl.result) | throw (.outside "operator result type")
  need result.usage "42501"
  let restr ← (get opts "restrict").mapM fun o => do estimator s false (← refOption s o)
  let est ← (get opts "join").mapM fun o => do estimator s true (← refOption s o)
  let comm := get opts "commutator"
  let neg := get opts "negator"
  need (validOperator r.name) "42602"
  need (l != 0 || (comm.isNone && est.isNone && !merge && !hash)) "42P13"
  need (result.oid == 16 || (neg.isNone && restr.isNone && est.isNone && !merge && !hash)) "42P13"
  covered (s.objects.closedOperators.contains r.name) "closed target operator"
  let before := OperatorObjectContract.operatorRow s.objects ⟨some ns,r.name⟩ (l,right)
  if let some old := before then
    need (old.implementation == 0) "42723"
    need (s.objects.catalog.superuser || old.owned) "42501"
  let (com,self,s1) ← link s comm true r ns l right
  let (negate,_,s2) ← link s1 neg false r ns l right
  let (oid,next) ← if let some old := before then pure (old.oid,s2) else allocate s2
  let com := if self then oid else com
  let defined := {(emptyOp oid ns r.name l right) with
    result := result.oid, implementation := impl.oid,
    commutator := com, negator := negate, restriction := restr.getD 0, joinEstimator := est.getD 0,
    canHash := hash, canMerge := merge}
  let next := updateOp next defined
  return {next with objects := {next.objects with operators := next.objects.operators.map fun o => {o with
    commutator := if o.oid == com && o.commutator == 0 then oid else o.commutator,
    negator := if o.oid == negate && o.negator == 0 then oid else o.negator}}}

structure Signature where
  types : List Ty
  names : List (Option Name)
  directCount : Nat
  variadic : Nat
  kind : String
  deriving Repr, BEq, Inhabited

def signature (s : State) (decl : AggregateDeclaration) (opts : List DefinitionOption) : Result Signature := do
  match decl with
  | .legacy =>
    let some o := get opts "basetype" | throw (.sql "42P13")
    if (← BaseTypeContract.text o).toLower == "any" then return ⟨[],[],0,0,"n"⟩
    let t ← typeOption s o
    return ⟨[t],[none],0,0,"n"⟩
  | .arguments direct ordered =>
    need (get opts "basetype" |>.isNone) "42P13"
    let sharedAny := ordered.isSome && direct.getLast?.any (·.mode == .variadic)
    let args := if sharedAny then direct else direct ++ ordered.getD []
    need (args.dropLast.all (·.mode != .variadic)) "42P13"
    let types ← args.mapM (fun a => writtenType s a.type "42P13")
    let ns := args.map (·.name)
    need (ns.filterMap id).Nodup "42P13"
    let var ← if args.getLast?.any (·.mode == .variadic) then do
      let some t := types.getLast? | throw (.outside "variadic type")
      match t.oid with
      | 2276 => pure 2276
      | 2277 => pure 2283
      | 5078 => pure 5077
      | _ => do
        covered (t.kind != "p") "polymorphic variadic type family"
        let some el := s.objects.catalog.types.find? (·.arrayOid == some t.oid)
          | if t.isArray then throw (.outside "array element type") else throw (.sql "42P13")
        pure el.oid
      else pure 0
    need (ordered.isNone || var == 0 || var == 2276) "0A000"
    return ⟨types,ns,if ordered.isSome then direct.length else 0,var,if ordered.isSome then "o" else "n"⟩

def initValue (t : Ty) (v : String) : Result Unit := do
  if t.kind == "p" || (t.isArray && v == "{}") || [25,1043].contains t.oid then return
  if t.isArray && t.oid == 1016 && v.startsWith "{" && v.endsWith "}" then
    -- A flat bigint[] input may contain any nonempty list of in-range integers.
    let items := ((v.drop 1).dropEnd 1).toString.splitOn ","
    if items.all (fun x => x.toInt?.any fun i =>
        x == toString i && -(2^63 : Int) ≤ i && i < 2^63) then return
  if [21,23,20].contains t.oid then
    if let some i := v.toInt? then
      let bits := if t.oid == 21 then 15 else if t.oid == 23 then 31 else 63
      need (i ≥ -(2^bits : Int) && i < 2^bits) "22003"
      return
    if v.toList.all Char.isAlpha && !v.isEmpty then throw (.sql "22P02")
  if t.oid == 1700 && v.toInt?.isSome then return
  throw (.outside "initial condition for the state type input function")

def aggregateOptions (opts : List DefinitionOption) :=
  opts.map fun o => {o with name := match o.name with
    | "sfunc1" => "sfunc" | "stype1" => "stype" | "initcond1" => "initcond" | k => k}

def aggregateArgs (s : State) (r : OpMemberRef) (decl : AggregateDeclaration) (opts : List DefinitionOption) :
    Result (Name × Signature × Ty × List DefinitionOption) := do
  let ns ← creation s r
  let opts := aggregateOptions opts
  -- Keep unrecognized attributes as PostgreSQL warnings. Known advanced
  -- attributes require their own support-function and dependency rules.
  covered (!(opts.any fun o => ["msfunc","minvfunc","mfinalfunc","mfinalfunc_extra","mfinalfunc_modify",
    "mstype","msspace","minitcond","serialfunc","deserialfunc","sortop"].contains o.name))
    "moving, serialized or sorted aggregate declaration"
  -- DefineAggregate parses Boolean options before checking for a
  -- missing STYPE or SFUNC and resolving argument type names.
  let flags ← (opts.filter (·.name == "hypothetical")).mapM BaseTypeContract.asBoolean
  let some st := get opts "stype" | throw (.sql "42P13")
  need ((get opts "sfunc").isSome) "42P13"
  let sig ← signature s decl opts
  let mut kind := sig.kind
  for enabled in flags do
    if enabled then
      need (kind == "o") "42P13"
      kind := "h"
  let sig := {sig with kind}
  let ids := sig.types.map (·.oid)
  covered (sig.types.all fun t => t.kind != "p" || [2276,2277,2283,5077,5078].contains t.oid)
    "polymorphic aggregate argument family"
  if kind == "h" then
    let grouped := ids.drop sig.directCount
    if !grouped.isEmpty then
      need (sig.variadic == 0 && (ids.take sig.directCount).drop (sig.directCount - grouped.length) == grouped) "42P13"
  let stateTy ← typeOption s st
  if stateTy.kind == "p" then
    if stateTy.oid == 2281 then need s.objects.catalog.superuser "42P13"
    else if [2277,2283].contains stateTy.oid then
      need (ids.any fun id => id == 2277 || id == 2283) "42P13"
    else if [5077,5078].contains stateTy.oid then
      need (ids.any fun id => id == 5077 || id == 5078) "42P13"
    else throw (.outside "polymorphic transition state resolution")
  return (ns,sig,stateTy,opts)

def modifyFlag (k : String) : Result String := match k.toLower with
  | "read_only" => pure "r" | "shareable" => pure "s" | "read_write" => pure "w" | _ => throw (.sql "42601")

def aggregate (s : State) (replace : Bool) (r : OpMemberRef) (decl : AggregateDeclaration)
    (opts : List DefinitionOption) : Result State := do
  let (ns,sig,st,opts) ← aggregateArgs s r decl opts
  let initial ← optText opts "initcond"
  if let some value := initial then initValue st value
  let parallel ← match (← optText opts "parallel").getD "unsafe" with
    | "safe" => pure "s" | "restricted" => pure "r" | "unsafe" => pure "u" | _ => throw (.sql "42601")
  let space ← match get opts "sspace" with
    | none => pure 0
    | some ⟨_,some (.numeric n)⟩ => do
      let some i := n.toInt? | throw (.sql "42601")
      covered (i ≥ -(2^31 : Int) && i < 2^31) "int32 transition state size"
      pure i
    | _ => throw (.sql "42601")
  let extra ← (get opts "finalfunc_extra").mapM BaseTypeContract.asBoolean
  let modify ← (← optText opts "finalfunc_modify").mapM modifyFlag
  let args := sig.types.map (·.oid)
  covered (args.length < 100) "PostgreSQL aggregate support function argument limit"
  let some transOpt := get opts "sfunc" | throw (.sql "42P13")
  let suffixArgs := if sig.kind != "n" && sig.directCount == args.length && sig.variadic != 0
    then args.getLast?.toList else args.drop sig.directCount
  let trans ← visibleFn s (← refOption s transOpt) (st.oid :: suffixArgs) true
  if sig.variadic == 2276 then need (s.variadicFunctions.contains (trans.oid,2276)) "42804"
  need (trans.result == st.oid) "42804"
  if s.strictFunctions.contains trans.oid && initial.isNone then
    covered (st.kind != "p") "binary coercions to polymorphic transition state"
    need (args.head?.any fun t => t == st.oid || s.binaryCoercions.contains (t,st.oid)) "42P13"
  let fin ← (get opts "finalfunc").mapM fun o => do
    let f ← visibleFn s (← refOption s o) (st.oid :: (if extra.getD false then args else args.take sig.directCount)) true
    if sig.variadic == 2276 && (extra.getD false || sig.directCount == args.length) then
      need (s.variadicFunctions.contains (f.oid,2276)) "42804"
    need (!(extra.getD false && s.strictFunctions.contains f.oid)) "42P13"
    return f
  let comb ← (get opts "combinefunc").mapM fun o => do
    let f ← visibleFn s (← refOption s o) [st.oid,st.oid] true
    need (f.result == st.oid) "42804"
    return f.oid
  let result := (fin.map (·.result)).getD st.oid
  let some ret := s.objects.catalog.types.find? (·.oid == result) | throw (.outside "aggregate result type")
  need (ret.oid != 2281 || args.contains 2281) "42P13"
  covered (ret.kind != "p" || ret.oid == 2275 ||
    ([2277,2283].contains ret.oid && args.any (fun id => id == 2277 || id == 2283))) "polymorphic aggregate result resolution"
  need (st.usage && ret.usage && sig.types.all (·.usage)) "42501"
  covered (s.objects.catalog.closedFunctions.contains r.name) "closed aggregate signature namespace"
  let old := OperatorObjectContract.procRow s.objects ⟨some ns,r.name⟩ args
  let (oid,next) ← if let some p := old then do
    need replace "42723"
    need (s.objects.catalog.superuser || p.owned) "42501"
    need (p.kind == "a") "42809"
    need (p.result == result) "42P13"
    let some a := s.objects.aggregates.find? (·.oid == p.oid) | throw (.outside "registered aggregate")
    need (a.kind == sig.kind) "42809"
    need (a.directCount == sig.directCount) "42P13"
    let some definition := s.aggregateRows.find? (·.oid == p.oid) | throw (.outside "replacement argument names")
    covered (definition.variadic == sig.variadic) "replacement variadic mode"
    need ((definition.argumentNames.zip sig.names).all fun (a,b) => a.isNone || a == b) "42P13"
    covered (!p.pinned && !a.protectedObject) "unpinned aggregate declaration"
    pure (p.oid,s)
    else do
      covered s.stockRoutineAcl "effective default routine privileges"
      allocate s
  let proc : Proc := ⟨oid,ns,r.name,args,result,"a",false,"i",true,old.all (·.executable),false⟩
  let known := next.objects.aggregates.find? (·.oid == oid)
  let effect : OperatorObjectContract.Aggregate := ⟨oid,sig.kind,sig.directCount,false,known.any (·.dependents)⟩
  let item : AggregateRow := ⟨oid,st.oid,trans.oid,(fin.map (·.oid)).getD 0,comb.getD 0,space,initial,
    extra.getD false,modify.getD (if sig.kind == "n" then "r" else "w"),parallel,sig.variadic,sig.names⟩
  let updatedCatalog := {next.objects.catalog with functions := (next.objects.catalog.functions.filter (·.oid != oid)) ++ [proc]}
  let updatedObjects := {next.objects with catalog := updatedCatalog, aggregates := (next.objects.aggregates.filter (·.oid != oid)) ++ [effect]}
  let variadics := (next.variadicFunctions.filter (·.1 != oid)) ++ (if sig.variadic == 0 then [] else [(oid,sig.variadic)])
  return {next with objects := updatedObjects, variadicFunctions := variadics, aggregateRows := (next.aggregateRows.filter (·.oid != oid)) ++ [item]}

inductive Transition (s : State) : CallableDefinition → State → Prop where
  | operator {obj : OpMemberRef} (name : names s path = .ok obj) (resolution : operator s obj opts = .ok after) :
      Transition s (.operator path opts) after
  | aggregate {obj : OpMemberRef} (name : names s path = .ok obj) (definition : aggregate s replace obj decl opts = .ok after) :
      Transition s (.aggregate replace path decl opts) after

structure Dependency where
  catalog : String
  oid : Nat
  referencedClass : String
  referencedOid : Nat
  deriving Repr, BEq, Inhabited

private def dependencies (s : State) (catalog : String) (oid : Nat) (types functions : List Nat) : List Dependency :=
  let ty := types.eraseDups.filter fun n => s.objects.catalog.types.any fun t => t.oid == n && !t.pinned
  let fn := functions.eraseDups.filter fun n => s.objects.catalog.functions.any fun f => f.oid == n && !f.pinned
  ty.map (Dependency.mk catalog oid "pg_type") ++ fn.map (Dependency.mk catalog oid "pg_proc")

/-- Direct pg_type and pg_proc dependency edges on the changed callable rows.
A transition state type is referenced through the transition function.
Commutator and negator columns use reciprocal links instead of pg_depend. -/
def changedDependencies (before after : State) : List Dependency :=
  let op := after.objects.operators.filter (!before.objects.operators.contains ·)
  let ag := after.aggregateRows.filter (!before.aggregateRows.contains ·)
  let operatorDeps := op.flatMap fun o =>
    dependencies after "pg_operator" o.oid [o.left,o.right,o.result] [o.implementation,o.restriction,o.joinEstimator]
  operatorDeps ++ (ag.flatMap fun a =>
    let proc := after.objects.catalog.functions.find? (·.oid == a.oid)
    dependencies after "pg_proc" a.oid ((proc.map fun p => p.result :: p.args).getD []) [a.trans,a.finalFn,a.combine])

structure Certificate (input : Option State) (c : CallableDefinition) where
  before : State
  supplied : input = some before
  beforeValid : legal before = true
  after : State
  transition : Transition before c after
  afterValid : legal after = true

end SQLean.CallableDefinitionContract
