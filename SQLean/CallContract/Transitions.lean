import SQLean.CallContract.Prerequisites
import SQLean.RoutineDropContract.Actions
import SQLean.RoutineContract.SQLInputs

/-! Independent, conditional procedure transitions for an empty table profile.
The selected declaration is an explicit hypothesis. CALL resolves OUT slots,
whereas a DROP identity uses the input OIDs and a separate dependency graph. -/
namespace SQLean.CallContract.Transitions
open Advanced
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return Prerequisites.compact source && obj.get? "tables" == some (.arr #[])

def callConditions := [
  "PostgreSQL 16.15, stock pg_catalog then public. The displayed declaration is the sole candidate or the exact stock overload. A missing declaration assumes no visible candidate. The public.int8_tbl composite has two bigint fields.",
  "Assume standard operators, casts, type input, default expressions, namespace USAGE and routine EXECUTE. OUT arguments are type checked. No expression, default or procedure is executed."]

inductive ArgType where
  | int4 | numeric | text | row | intArray | numArray | element | polyArray | unknown | null
  deriving BEq, Repr

def ArgType.label : ArgType → String
  | .int4 => "int4" | .numeric => "numeric" | .text => "text" | .row => "public.int8_tbl"
  | .intArray => "int4[]" | .numArray => "numeric[]" | .element => "anyelement"
  | .polyArray => "anyarray" | .unknown => "unknown" | .null => "null"

def ArgType.column : ArgType → String
  | .int4 => "int32" | .intArray => "integer[]" | t => t.label

structure Formal where
  name : Name
  type : ArgType
  mode : RoutineMode := .input

private def modeCode : RoutineMode → String
  | .input => "i" | .inout => "b" | .output => "o" | .variadic => "v"

inductive Kind where
  | procedure | function | aggregate
  deriving BEq

private def kindCode : Kind → String
  | .procedure => "p" | .function => "f" | .aggregate => "a"

structure Declaration where
  formals : List Formal
  defaults : List (Nat × Nat) := []
  kind : Kind := .procedure

private def arg (n : Name) (t : ArgType) (m : RoutineMode := .input) : Formal := ⟨n,t,m⟩

def declaration : Name → Option Declaration
  | "priv_testproc1" => some {formals := [arg "" .int4]}
  | "p1" | "proc_with_utility_stmt" | "ptest2" => some {formals := []}
  | "sum_one" => some {formals := [arg "i" .int4]}
  | "sum_two" => some {formals := [arg "i" .int4,arg "j" .int4]}
  | "ptest1" | "ptest1s" | "ptest8" => some {formals := [arg "x" .text]}
  | "ptest3" => some {formals := [arg "y" .text]}
  | "ptest4a" => some {formals := [arg "a" .int4 .inout,arg "b" .int4 .inout]}
  | "ptest4c" => some {formals := [arg "comp" .row .inout]}
  | "ptest5" => some {formals := [arg "a" .int4,arg "b" .text,arg "c" .int4], defaults := [(2,100)]}
  | "ptest6" => some {formals := [arg "a" .int4,arg "b" .element]}
  | "ptest6a" => some {formals := [arg "a" .element .inout,arg "b" .element .output]}
  | "ptest6b" => some {formals := [arg "a" .element,arg "b" .element .output,arg "c" .polyArray .output]}
  | "ptest6c" => some {formals := [arg "a" .element .inout,arg "b" .element .inout]}
  | "ptest7" => some {formals := [arg "a" .text,arg "b" .text]}
  | "ptest9" => some {formals := [arg "a" .int4 .output]}
  | "ptest10" => some {formals := [arg "a" .int4 .output,arg "b" .int4,arg "c" .int4]}
  | "ptest11" => some {formals := [arg "a" .int4 .output,arg "b" .intArray .variadic]}
  | "random" | "version" => some {formals := [], kind := .function}
  | "sum" => some {formals := [arg "" .int4], kind := .aggregate}
  | _ => none

private def number? : Advanced.Expr → Option ArgType
  | .literal (.int n) => if n ≤ 2147483647 then some .int4 else none
  | .decimal s => do
    let [a,b] := s.splitOn "." | none
    guard (s.length ≤ 100 && !a.isEmpty && (a ++ b).toList.all Char.isDigit)
    return .numeric
  | _ => none

private def operand? : Advanced.Expr → Option ArgType
  | .null => some .null
  | .literal (.text _) => some .unknown
  | .binary .div a b => do
    let t ← number? a
    guard (number? b == some t)
    return t
  | .concat (.literal (.text _)) (.literal (.text _)) => some .text
  | .least xs => do
    guard (!xs.isEmpty && xs.all fun x => x matches .literal (.text _))
    return .text
  | .call ["substring"] [.cast (.cast (.call ["random"] []) ⟨.numeric,[20,15]⟩) ⟨.text,[]⟩,a,b] => do
    guard (number? a == some .int4 && number? b == some .int4)
    return .text
  | e => number? e

private def slots? (cmd : ProcedureCall) (d : Declaration) : Option (List Nat) := do
  let variadic := d.formals.getLast?.any (·.mode == .variadic)
  guard (!variadic || cmd.namedArguments.isEmpty)
  let slots ← (List.range cmd.arguments.length).mapM fun i =>
    match cmd.namedArguments.lookup i with
    | some (n,_) => d.formals.findIdx? fun a => a.name == n && !n.isEmpty
    | none => if variadic then some (min i (d.formals.length - 1))
      else if i < d.formals.length then some i else none
  guard ((variadic || slots.Nodup) && (List.range d.formals.length).all fun i =>
    slots.contains i || (d.defaults.lookup i).isSome)
  return slots

private def specialize? (element : Option ArgType) : ArgType → Option ArgType
  | .element => element
  | .polyArray => match element with
    | some .int4 => some .intArray | some .numeric => some .numArray | _ => none
  | t => some t

structure Binding where
  actual : List ArgType
  slots : List Nat
  element : Option ArgType
  output : List (Name × ArgType)
  issue : Option String

/-- Resolve a single candidate after name and arity selection. Unknown strings
are admitted only at text targets. Unsupported coercions do not imply failure. -/
def resolve? (cmd : ProcedureCall) (candidate : Option Declaration) : Option Binding := do
  guard (cmd.modifier == .ordinary && cmd.orderBy.isEmpty && !cmd.variadic &&
    namesInOrder cmd && cmd.arguments.length ≤ 100)
  let actual ← cmd.arguments.mapM operand?
  let some d := candidate | do
    guard (cmd.schema.isNone && actual.isEmpty && cmd.name == "nonexistent")
    return ⟨actual,[],none,[],some "42883"⟩
  guard (cmd.schema.all (· == (if d.kind == .procedure then "public" else "pg_catalog")))
  let slots ← slots? cmd d
  let args ← slots.mapM fun i => d.formals[i]?
  let pairs := args.zip actual
  let witnesses := pairs.filterMap fun (a,t) =>
    if a.type == .element && [ArgType.int4,.numeric].contains t then some t else none
  let element := witnesses.head?
  guard (witnesses.all fun t => some t == element)
  let target ← args.mapM fun a =>
    if a.mode == .variadic && a.type == .intArray then some ArgType.int4 else specialize? element a.type
  if d.kind != .procedure then
    guard (target == actual)
    return ⟨actual,slots,element,[],some "42809"⟩
  let conversions := actual.zip target
  if conversions.contains (.numeric,.int4) then
    guard (actual.length == 1)
    return ⟨actual,slots,element,[],some "42883"⟩
  guard (conversions.all fun (a,t) => a == t || a == .null || (a == .unknown && t == .text))
  let output ← (d.formals.filter fun a => [RoutineMode.output,.inout].contains a.mode).mapM fun a => do
    return (a.name, ← specialize? element a.type)
  return ⟨actual,slots,element,output,none⟩

/-- A default can fill an absent slot. Only the final variadic formal
may consume more than one actual expression. -/
abbrev accountsFor (d : Declaration) (slots : List Nat) :=
  (∀ i ∈ slots, i < d.formals.length) ∧
  (∀ i ∈ List.range d.formals.length, i ∈ slots ∨ (d.defaults.lookup i).isSome = true) ∧
  (∀ i ∈ slots, slots.count i ≤ 1 ∨ d.formals[i]?.map (·.mode) = some .variadic)

private def accounted (d : Option Declaration) (slots : List Nat) : Bool :=
  match d with
  | some decl => decide (accountsFor decl slots)
  | none => slots.isEmpty

structure Call (source : String) (cmd : ProcedureCall) where
  empty : compact source = true
  binding : Binding
  resolution : resolve? cmd (declaration cmd.name) = some binding
  arity : binding.slots.length = cmd.arguments.length
  supplied : accounted (declaration cmd.name) binding.slots = true

theorem Call.slots (c : Call source cmd) (selected : declaration cmd.name = some d) :
    accountsFor d c.binding.slots := by
  have h := c.supplied
  rw [selected] at h
  exact of_decide_eq_true h

theorem Call.unique (c : Call source cmd) (candidate : Option Declaration)
    (same : candidate = declaration cmd.name) (other : resolve? cmd candidate = some b) :
    b = c.binding := by
  subst candidate
  exact Option.some.inj (other.symm.trans c.resolution)

def call? (source : String) (cmd : ProcedureCall) : Option (Call source cmd) := do
  if empty : compact source then
    match step : resolve? cmd (declaration cmd.name) with
    | some b =>
      if h : b.slots.length = cmd.arguments.length then
        if supplied : accounted (declaration cmd.name) b.slots then
          return ⟨empty,b,step,h,supplied⟩
        else none
      else none
    | none => none
  else none

def Call.issue (c : Call source cmd) := c.binding.issue

def Call.columns (c : Call source cmd) := c.binding.output.map fun (n,t) =>
  Json.mkObj [("name",toJson n),("type",toJson t.column),("nullable",toJson true)]

private def signatureJson (n : Name) : Json := Id.run do
  let some d := declaration n | return .null
  return Json.mkObj [("schema",toJson (if d.kind == .procedure then "public" else "pg_catalog")),
    ("name",toJson n),("kind",toJson (kindCode d.kind)),("defaultIntegers",toJson d.defaults),
    ("parameters",toJson (d.formals.map fun a => Json.mkObj
      [("name",toJson a.name),("mode",toJson (modeCode a.mode)),("type",toJson a.type.label)]))]

def Call.json (c : Call source cmd) := Json.mkObj [
  ("signature",signatureJson cmd.name),("actualTypes",toJson (c.binding.actual.map ArgType.label)),
  ("positions",toJson c.binding.slots),("element",toJson (c.binding.element.map ArgType.label)),
  ("output",toJson c.columns),("issue",toJson c.issue)]

def bodyConditions := [
  "Quoted SQL procedure body under PostgreSQL 16.15 with check_function_bodies enabled. The displayed public procedure is the only visible overload and its signature is stable.",
  "Assume the enclosing procedure can be installed, no shadowing of parameter names, standard casts and appropriate privileges. This checks body analysis only."]

/-- Give the existing SQL checker concrete definitions for supported
callee interfaces. Body effects of the callee are immaterial at this stage. -/
private def environment? (name : Name) : Option Registry := do
  let d ← declaration name
  guard (d.kind == .procedure && d.defaults.isEmpty)
  let args ← d.formals.mapM fun a => do
    let type ← match a.type with
      | .int4 => some TypeName.int | .text => some TypeName.text | _ => none
    guard ([RoutineMode.input,.inout].contains a.mode && !a.name.isEmpty)
    return RoutineArgument.mk (some a.name) ⟨type,[]⟩ a.mode
  let r : Routine := {name, schema := some "public", arguments := args, result := .procedure, body := .plpgsql .done}
  return ⟨["pg_catalog","public"],[r],none⟩

inductive BodyDecision (r : Routine) (reg : Registry) where
  | accepted (proof : RoutineContract.Certificate .basicV37 [] r {registry := some reg})
  | refused (d : SelectContract.Diagnostic)
      (step : RoutineContract.check .basicV37 [] r 1024 {registry := some reg} = .error (.invalid d))
      (code : d.code = "postgresql.0A000")

structure Body (source : String) {r : Routine} (req : RoutineContract.SQLInputs.Request r) where
  empty : compact source = true
  name : Name
  slots : List (List Nat)
  outputs : List Nat
  selected : req.plan = .procedure name slots outputs
  reg : Registry
  projected : environment? name = some reg
  concrete : reg.concrete = true
  checked : RegistryValid .basicV37 [] reg
  decision : BodyDecision r reg

def body? (source : String) {r : Routine} (req : RoutineContract.SQLInputs.Request r) :
    Option (Body source req) := do
  if empty : compact source then
    match selected : req.plan with
    | .procedure name slots outputs =>
      match h : environment? name with
      | some reg =>
        if concrete : reg.concrete then
          let checked ← (checkRegistry .basicV37 [] reg 1024).toOption
          match step : RoutineContract.check .basicV37 [] r 1024 {registry := some reg} with
          | .ok c => return ⟨empty,name,slots,outputs,selected,reg,h,concrete,checked.down,.accepted c.down⟩
          | .error (.invalid d) =>
            if code : d.code = "postgresql.0A000" then
              return ⟨empty,name,slots,outputs,selected,reg,h,concrete,checked.down,.refused d step code⟩
            else none
          | _ => none
        else none
      | none => none
    | _ => none
  else none

def Body.issue (c : Body source req) : Option String :=
  match c.decision with | .accepted _ => none | .refused .. => some "0A000"

def Body.json (c : Body source req) : Json := Json.mkObj [
  ("signature",signatureJson c.name),("inputSlots",toJson c.slots),
  ("inoutPositions",toJson c.outputs),("issue",toJson c.issue)]

def dropConditions := [
  "PostgreSQL 16.15, stock pg_catalog then public, actor sqlean_test. The displayed input signature identifies a single owned, unpinned ordinary routine of that kind. A skip assumes the named no_such_schema or no_such_type is absent.",
  "The actor has schema USAGE. pg_temp denotes the actor's private temporary schema. Public application types are domains over int4 except hstore and its implicit array from the extension. Application OIDs are symbolic.",
  "The routine has normal dependencies on its namespace and application input types, with no dependents, internal or extension ownership or further deletion edges. Locks, event triggers and concurrent changes remain external."]

open RoutineDropContract
open ObjectOwnerContract (Object)

private def catalogTypes : List (Name × Nat) :=
  [("bool",16),("int4",23),("text",25),("oid",26),("regclass",2205),
   ("record",2249),("cstring",2275),("any",2276),("anyarray",2277),("internal",2281),
   ("anyelement",2283),("anyenum",3500),("anyrange",3831),("anymultirange",4537),
   ("anycompatiblemultirange",4538),("anycompatible",5077),("anycompatiblearray",5078),
   ("anycompatiblenonarray",5079),("anycompatiblerange",5080)]

private def applicationTypes : List (Name × Nat) :=
  [("rainbow",16384),("myvarchar",16385),("base_type",16386),("p2",16387),
   ("hstore",16388),("_hstore",16389)]

private def typeKey? (t : DataType) : Option Name := do
  guard (t.modifiers.isEmpty)
  let (schema,n) ← ConversionContract.typeName t.name.scalarBase
  if n == "no_such_type" then
    guard (schema.all (· == "no_such_schema") && !t.name.isArray)
    return n
  if t.name.isArray then
    guard (schema.all (· == "public") && n == "hstore")
    return "_hstore"
  guard (n != "_hstore" && n != "any" && ((schema.all (· == "pg_catalog") &&
    (catalogTypes.lookup n).isSome) || (schema.all (· == "public") && (applicationTypes.lookup n).isSome)))
  return n

structure Identity where
  schema : Name
  types : List Name
  oids : List Nat
  missing : Bool

def identity? (cmd : DropRoutine) : Option Identity := do
  let ns := cmd.schema.getD "public"
  guard (cmd.types.length ≤ 100 && RoutineContract.exactIdentifier cmd.name &&
    (cmd.name == "concat" || !InitialCatalog.routineNames.contains cmd.name) && !cmd.name.startsWith "_pg_" &&
    ["public","pg_temp","testns","no_such_schema"].contains ns)
  let types ← cmd.types.mapM typeKey?
  if ns == "no_such_schema" || types.contains "no_such_type" then
    guard cmd.ifExists
    return ⟨ns,types,[],true⟩
  if cmd.name == "concat" then guard (types == ["text","anyarray"])
  if cmd.kind == .procedure then guard (types.isEmpty && ns == "testns")
  if types.contains "internal" then guard (types == ["internal","oid","internal","int4"])
  if types.contains "record" then guard (types == ["record","record"])
  if types.contains "cstring" then guard (types == ["cstring"])
  let ids ← types.mapM fun n => (catalogTypes ++ applicationTypes).lookup n
  return ⟨ns,types,ids,false⟩

private def object (catalog : String) (oid : Nat) (schema : Option Name)
    (name kind : Name) : Object :=
  ⟨catalog,oid,schema,name,Actions.actor,kind,[],none,none,none,false,false,none,false,false⟩

/-- System objects are projected for lookup, only the user routine is closed
for deletion. The type OIDs are resolved again by the DROP checker. -/
def graph (cmd : DropRoutine) (key : Identity) : State :=
  let ns := if key.schema == "no_such_schema" then "public" else key.schema
  let schema := object "pg_namespace" (if ns == "public" then 2200 else 24576) none ns ""
  let extra := if ns == "public" then [] else [object "pg_namespace" 2200 none "public" ""]
  let system := catalogTypes.map fun (n,i) =>
    object "pg_type" i (some "pg_catalog") n (if i ≥ 2249 then "p" else "b")
  let app := (applicationTypes.filter fun (n,_) =>
    key.types.contains n || (["hstore","_hstore"].contains n &&
      key.types.any (["hstore","_hstore"].contains ·))).map fun (n,i) =>
    {(object "pg_type" i (some "public") n (if i ≥ 16388 then "b" else "d")) with
      arrayOid := if n == "hstore" then some 16389 else none, implicitArray := n == "_hstore"}
  let routines := if key.missing then [] else
    [{(object "pg_proc" 32768 (some ns) cmd.name (Actions.kind cmd.asRemoval)) with args := key.oids}]
  let other := if cmd.name == "concat" then
    [{(object "pg_proc" 3058 (some "pg_catalog") "concat" "f") with args := [2276]}] else []
  let objects := [schema,object "pg_namespace" 11 none "pg_catalog" ""] ++ extra ++ system ++ app ++ routines ++ other
  let path := ["pg_catalog","public"]
  let roles := [ObjectOwnerContract.Role.mk Actions.actor true true true true ["public"] []]
  let keys := (objects.map fun o => (o.catalog,o.name)) ++
    [("pg_proc",cmd.name),("pg_type","no_such_type"),("pg_namespace","no_such_schema")]
  let owners : ObjectOwnerContract.State := ⟨"postgres",Actions.actor,Actions.actor,roles,path,
    (ns :: path).eraseDups,objects,if ns == "pg_temp" then none else some keys.eraseDups⟩
  let names : RenameContract.State := ⟨owners,[],[],(routines ++ other).map fun o => ⟨o.oid,o.args⟩⟩
  let deps := routines.flatMap fun r =>
    (schema :: app.filter (fun t => r.args.contains t.oid)).map fun o =>
      Dependency.mk (objAddr r) (objAddr o) "n"
  ⟨names,[],if ns == "pg_temp" then some ns else none,[],deps,routines.map objAddr,[]⟩

structure Drop (source : String) (cmd : DropRoutine) where
  empty : compact source = true
  key : Identity
  selected : identity? cmd = some key
  proof : RoutineDropContract.Certificate (graph cmd key) cmd.asRemoval
  target : proof.output.targets = [if key.missing then none else some 32768]
  removed : proof.output.removed = (graph cmd key).closed

theorem Drop.unique (c : Drop source cmd)
    (other : RoutineDropContract.Certificate (graph cmd c.key) cmd.asRemoval) :
    other.output = c.proof.output := Except.ok.inj (other.step.symm.trans c.proof.step)

private theorem survivorFrame {s : State} {cmd : RoutineRemoval} {out : Output}
    (step : transition s cmd = .ok out) (o : Object) :
    o ∈ out.after.names.owners.objects ↔
    o ∈ s.names.owners.objects ∧ ¬ Covered out.removed (objAddr o) := by
  unfold transition at step
  cases target : lookupTargets (nameSlice s cmd) cmd with
  | error e => simp [target,bind,Except.bind] at step
  | ok ids =>
    rw [target] at step
    simp only [bind,Except.bind] at step
    split at step
    · cases step
      simp [Covered]
    · generalize removed : deleteAddresses s _ _ = res at step
      cases res with
      | error e => contradiction
      | ok pair =>
        rcases pair with ⟨after,deleted⟩
        cases step
        exact (removal_survivors removed).object_iff

theorem Drop.survives (c : Drop source cmd) (o : Object) :
    o ∈ c.proof.output.after.names.owners.objects ↔
    o ∈ (graph cmd c.key).names.owners.objects ∧ ¬ Covered (graph cmd c.key).closed (objAddr o) := by
  rw [← c.removed]
  exact survivorFrame c.proof.step o

def drop? (source : String) (cmd : DropRoutine) : Option (Drop source cmd) := do
  if empty : compact source then
    match h : identity? cmd with
    | some key =>
      let proof ← (RoutineDropContract.check (graph cmd key) cmd.asRemoval).toOption
      if target : proof.output.targets = [if key.missing then none else some 32768] then
        if removed : proof.output.removed = (graph cmd key).closed then
          return ⟨empty,key,h,proof,target,removed⟩
        else none
      else none
    | none => none
  else none

def Drop.json (c : Drop source cmd) := Json.mkObj [
  ("schema",toJson c.key.schema),("name",toJson cmd.name),("kind",toJson (Actions.kind cmd.asRemoval)),
  ("types",toJson c.key.types),("inputOids",toJson c.key.oids),
  ("targets",toJson c.proof.output.targets),("removed",toJson c.proof.output.removed),
  ("dependencies",toJson (graph cmd c.key).dependencies)]

end SQLean.CallContract.Transitions
