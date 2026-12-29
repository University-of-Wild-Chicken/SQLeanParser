import SQLean.ConversionContract.Checker
import SQLean.HandlerContract.Bootstrap
import SQLean.InitialCatalog.Callable
import SQLean.InitialCatalog.RoutineLookup
import SQLean.RoutinePropertyContract.Spec

/-! Routine identities and support procedures on the unmodified cluster.
A bare name, an explicit function signature, and a handler signature supplied
by the command have different lookup rules. No routine body is executed. -/
namespace SQLean.InitialCatalog.CallableAnalysis
open Advanced
open Lean (Json toJson)
open ConversionContract (Proc)

def profileName := "sqlean-pg16-stock-callable-analysis-v0.1"

def conditions : List String :=
  ["PostgreSQL 16.15 database postgres, bootstrap superuser sqlean_test, default search path, empty public schema, no temporary objects, hooks, concurrent DDL or event triggers.",
   "The stock routine signatures, attributes, pins, type identities, languages and access methods are unchanged. Only plpgsql is installed. There are no transforms or foreign wrappers. Changes project the addressed catalog fields and omit fresh OIDs."]

def relevant : Advanced.Statement → Bool
  | .conversionDDL _ | .routineProperties _ | .routineRemoval _ | .callableDefinition (.operator ..)
  | .handlerDDL (.accessMethod ..) | .foreignDDL (.wrapper true ..) => true
  | _ => false

private def proc (oid : Nat) (name : Name) (inputs : List Nat) (result : Nat) (vol := "i") : Proc :=
  ⟨oid,"pg_catalog",name,inputs,result,"f",false,vol,true,true,true⟩

/-- A complete overload set for each listed name. In particular the
polymorphic lower functions cannot satisfy a request for lower(internal). -/
def procedures : List Proc :=
  let absolute := [700,701,20,23,21,1700].filterMap fun ty =>
    (RoutineLookup.absOid [ty]).map fun oid => proc oid "abs" [ty] ty
  absolute ++ [proc 1251 "int4abs" [23] 23, proc 1253 "int2abs" [21] 21,
    proc 1230 "int8abs" [20] 20, proc 3060 "left" [25,23] 25, proc 3061 "right" [25,23] 25,
    proc 870 "lower" [25] 25, proc 3848 "lower" [3831] 2283, proc 4235 "lower" [4537] 2283,
    proc 2316 "postgresql_fdw_validator" [1009,26] 16, proc 3721 "prsd_lextype" [2281] 2281,
    proc 2406 "int4recv" [2281] 23, proc 331 "hashhandler" [2281] 325 "v",
    proc 333 "ginhandler" [2281] 325 "v", proc 334 "spghandler" [2281] 325 "v",
    proc 335 "brinhandler" [2281] 325 "v"]

private def visible (n : Name) := procedures.filter (·.name == n)

inductive Effect where
  | transform (row : ConversionContract.Transform)
  | method (row : HandlerContract.AccessMethod)
  | operator (row : CallableDefinitionContract.Op)
  | property (p : Proc) (before after : RoutinePropertyContract.Attributes)

def Effect.json : Effect → Json
  | .transform r => Json.mkObj [("type",toJson r.type),("language",toJson r.language),
      ("fromSql",toJson r.fromSql),("toSql",toJson r.toSql)]
  | .method r => Json.mkObj [("name",toJson r.name),("table",toJson r.table),("handler",toJson r.handler)]
  | .operator r => Json.mkObj [("schema",toJson r.schema),("name",toJson r.name),
      ("left",toJson r.left),("right",toJson r.right),("result",toJson r.result),
      ("implementation",toJson r.implementation)]
  | .property p b a => Json.mkObj [("oid",toJson p.oid),("name",toJson p.name),
      ("inputs",toJson p.args),("before",attrs b),("after",attrs a)]
where
  attrs (a : RoutinePropertyContract.Attributes) := Json.mkObj
    [("strict",toJson a.strict),("parallel",toJson a.parallelSafety)]

inductive Verdict where
  | reject (code message : String)
  | write (effect : Effect)

structure Decision where
  rule : String
  candidates : List Nat
  verdict : Verdict

private def reject (rule code detail : String) (rows : List Proc := []) : Decision :=
  ⟨rule,rows.map (·.oid),.reject code detail⟩

private def schemaError (rule : String) := reject rule "3F000" "The specified schema does not exist"

private def languages : List ConversionContract.Language :=
  [⟨"internal",12,true,true⟩,⟨"c",13,true,true⟩,⟨"sql",14,true,true⟩,⟨"plpgsql",13666,true,false⟩]

private def catalog (extra : List Name := []) : ConversionContract.State :=
  {Callable.initial.objects.catalog with
   usableSchemas := ["pg_catalog","public"]
   closedFunctions := (procedures.map (·.name) ++ extra).eraseDups, functions := procedures, languages}

private def baseType (t : RoutineTargetType) : Bool :=
  (ConversionContract.resolveType (catalog []) t).toOption.any fun x => x.kind == "b" && !x.isArray

/-- The prerequisite failure is decisive before inspecting the directed
pg_cast key. Do not use the projection to infer an absent cast. -/
private def cast (a b : RoutineTargetType) (fn : RoutineTarget) : Option Decision := do
  guard (baseType a && baseType b && fn.arguments.isNone && fn.indirection.isEmpty)
  if let .error (.sql "3F000") := RoutineLookup.namespaceOf fn.path then
    return schemaError "cast-schema"
  let n ← fn.path.getLast?
  let rows := visible n
  guard (rows.length > 1)
  let .error (.sql "42725") := ConversionContract.resolveFunction (catalog []) fn | none
  return reject "cast-overloads" "42725" "The cast function name is not unique" rows

private def arm (fn : RoutineTarget) : Option Name := do
  let .ok (ns,n) := RoutineLookup.namespaceOf fn.path | none
  guard (ns.all (· == "pg_catalog") && fn.indirection.isEmpty &&
    (["prsd_lextype","int4recv"].contains n || !routineNames.contains n))
  guard (fn.arguments.all fun args => args.length == 1 && args.all fun a =>
    a.name.isNone && a.mode == .unspecified && (RoutineLookup.inputOid a).toOption == some 2281)
  return n

private def convert (cmd : ConversionDDL) : Option Decision := do
  match cmd with
  | .createCast a b (.function fn) _ => cast a b fn
  | .dropTransform false ty lang _ =>
    if let .error (.sql "3F000") := RoutineLookup.inputOid ⟨none,.unspecified,ty⟩ then
      return schemaError "transform-schema"
    guard (baseType ty && languages.any (·.name == lang))
    let .error (.invalid d) := ConversionContract.check (some (catalog [])) cmd | none
    guard (d.code == "postgresql.42704")
    return reject "transform-missing" "42704" "No transform exists for this type and language"
  | .createTransform _ ty lang fr dest =>
    guard (baseType ty && languages.any (·.name == lang))
    let names ← (fr.toList ++ dest.toList).mapM arm
    let s := catalog names
    let rows := names.flatMap visible
    match ConversionContract.check (some s) cmd with
    | .ok c =>
      let [row] := c.after.transforms | none
      return ⟨"transform-register",rows.map (·.oid),.write (.transform row)⟩
    | .error (.invalid d) =>
      guard (d.code == "postgresql.42883")
      let _ ← ConversionContract.refuteIdentity? s cmd "42883"
      return reject "transform-handler" "42883" "The transform function does not exist" rows
    | _ => none
  | _ => none

/-- These edits are independent of all other rows and of GUC settings.
The edit is still a catalog write when the new value equals the old one. -/
def edit (before : RoutinePropertyContract.Attributes) (prop : RoutineProperty) :
    Option {after // ∀ objects state, RoutinePropertyContract.Property objects state before prop after} :=
  match prop with
  | .strict b => some ⟨{before with strict := b},fun _ _ => .strict⟩
  | .parallelSafety p =>
    if h : p ∈ ["safe","restricted","unsafe"] then
      some ⟨{before with parallelSafety := p},fun _ _ => .parallelSafety h⟩
    else none
  | _ => none

private def properties (cmd : AlterRoutineProperties) : Option Decision := do
  let id := cmd.identity
  guard (cmd.kind == .function && id.schema.all (· == "pg_catalog") && id.name == "abs")
  let [prop] := cmd.properties | none
  let rows := visible id.name
  let some args := id.arguments | do
    guard (rows.length > 1)
    return reject "routine-overloads" "42725" "The target function name is not unique" rows
  let args ← args.mapM fun t => (RoutineLookup.inputOid ⟨none,.unspecified,.named ⟨t,false,false,[]⟩⟩).toOption
  let [p] := rows.filter (·.args == args) | none
  let before : RoutinePropertyContract.Attributes := ⟨p.oid,false,"immutable",true,false,false,"safe",1,0,none,none,[]⟩
  let after ← edit before prop
  return ⟨"routine-properties",[p.oid],.write (.property p before after.val)⟩

/-- IF EXISTS skips only the absent items. Verify the entire list before
checking whether the dependency manager can delete the remaining roots. -/
private def removal (cmd : RoutineRemoval) : Option Decision := do
  guard (cmd.ifExists && cmd.kind == .function && !cmd.rest.isEmpty)
  let targets ← (cmd.first :: cmd.rest).mapM fun f => do
    guard (f.arguments.isNone && f.indirection.isEmpty)
    let .ok (ns,n) := RoutineLookup.namespaceOf f.path | none
    if ns == some "public" || !routineNames.contains n then return none
    let [p] := visible n | none
    guard (p.pinned && p.oid < 12000)
    return some p
  let rows := targets.filterMap id
  guard (!rows.isEmpty && (rows.map (·.oid)).Nodup)
  return reject "routine-pinned" "2BP01" "The database system requires a selected function" rows

private def method (cmd : HandlerDDL) : Option Decision := do
  let .accessMethod _ n f := cmd | none
  let rows := visible f.name
  guard (TableNamespace.idOK n && f.schema.all (· == "pg_catalog") && f.database.isNone && !rows.isEmpty)
  let old := HandlerContract.Bootstrap.inventory [f.name]
  guard (!old.methods.any (·.name == n))
  let s := {old with functions := old.functions ++ rows}
  match HandlerContract.check (some s) cmd 1024 with
  | .ok c =>
    let row ← c.after.methods.find? (·.name == n)
    return ⟨"access-method",rows.map (·.oid),.write (.method row)⟩
  | .error (.invalid d) =>
    guard (d.code == "postgresql.42883")
    return reject "method-handler" "42883" "No access method handler has the required internal input" rows
  | _ => none

private def wrapper (n : Name) (path : List Name) : Option Decision := do
  guard (TableNamespace.idOK n)
  let .ok (ns,name) := RoutineLookup.namespaceOf path | none
  let rows := visible name
  guard (ns.all (· == "pg_catalog") && !rows.isEmpty && !rows.any (·.args.isEmpty))
  return reject "wrapper-handler" "42883" "No zero-argument handler exists for this wrapper" rows

private def unary (path : List Name) (opts : List DefinitionOption) : Option Decision := do
  let base := Callable.initial
  let .ok obj := CallableDefinitionContract.names base path | none
  guard (obj.schema.all (· == "public") && path.length ≤ 2 &&
    opts.length == 2 && (opts.map (·.name)).contains "rightarg")
  let opt ← opts.find? fun o => ["function","procedure"].contains o.name
  let some (.name parts) := opt.value | none
  let .ok (ns,n) := RoutineLookup.namespaceOf parts | none
  guard (ns.all (· == "pg_catalog") && ["int2abs","int4abs","int8abs","abs"].contains n)
  let rows := visible n
  let c := base.objects.catalog
  let projected := {c with closedFunctions := [n], functions := rows}
  let s := {base with objects := {base.objects with catalog := projected, closedOperators := [obj.name]}}
  guard (CallableDefinitionContract.legal s)
  let .ok after := CallableDefinitionContract.operator s obj opts | none
  let [row] := after.objects.operators | none
  guard (CallableDefinitionContract.legal after && row.schema == "public" && row.left == 0 &&
    [21,23,20].contains row.right && row.result == row.right)
  return ⟨"prefix-operator",[row.implementation],.write (.operator row)⟩

def derive (reason : String) (stmt : Advanced.Statement) : Option Decision :=
  match reason,stmt with
  | "conversion.catalog",.conversionDDL cmd => convert cmd
  | "routine_property.state",.routineProperties cmd => properties cmd
  | "routine_drop.catalog",.routineRemoval cmd => removal cmd
  | "handler.catalog",.handlerDDL cmd => method cmd
  | "foreign.catalog",.foreignDDL (.wrapper true n [⟨false,some path⟩] []) => wrapper n path
  | "callable_definition.coverage",.callableDefinition (.operator path opts) => unary path opts
  | _,_ => none

structure Result where
  stmt : Advanced.Statement
  reason : String
  decision : Decision
  derived : derive reason stmt = some decision

def Result.issue (r : Result) : Option SelectContract.Diagnostic :=
  match r.decision.verdict with
  | .reject code message => some ⟨"postgresql." ++ code,message⟩
  | .write _ => none

def Result.unchanged (r : Result) : Bool := r.issue.isSome

def Result.json (r : Result) : Json :=
  let (state, effect) := match r.decision.verdict with
    | .reject code _ => (code,Json.null)
    | .write e => ("00000",e.json)
  Json.mkObj [("rule",toJson r.decision.rule),("candidates",toJson r.decision.candidates),
    ("sqlstate",toJson state),("effect",effect)]

theorem Result.unique (a b : Result) (stmt : a.stmt = b.stmt) (reason : a.reason = b.reason) :
    a.decision = b.decision := by
  have h := a.derived
  rw [stmt,reason,b.derived] at h
  exact (Option.some.inj h).symm

def check? (reason : String) (stmt : Advanced.Statement) : Option Result := do
  let ⟨decision,h⟩ ← (derive reason stmt).attach
  return ⟨stmt,reason,decision,h⟩

end SQLean.InitialCatalog.CallableAnalysis
