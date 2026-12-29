import SQLean.OperatorObjectContract.Checker
import SQLean.OperatorObjectContract.Json
import SQLean.InitialCatalog.Objects
import SQLean.IndexContract.Lookup

/-! Conditional single-signature changes against a compact table input.
Use the initial resolver before extending the catalog. This keeps stock
objects, missing namespaces and absent operand types distinct. -/
namespace SQLean.OperatorObjectContract.Transitions
open Advanced
open Lean (Json toJson)

def conditions := [
  "PostgreSQL 16.15, UTF8, bootstrap superuser in postgres with search path pg_catalog, public. Fresh catalog plus exactly the displayed application operator or ordinary aggregate when supplied. Application OIDs are local address witnesses.",
  "No dependencies on the application object, extension membership, concurrent DDL or event triggers. Boolean estimators start at eqsel and eqjoinsel. Only the indicated stock estimator signatures are available for the requested names. The projection covers the operator or the aggregate and its pg_proc row."]

private def path := ["pg_catalog","public"]
private def types : List ConversionContract.TypeEntry :=
  [(16,"bool",1,true,"c"),(20,"int8",8,true,"d"),(23,"int4",4,true,"i"),
   (600,"point",16,false,"d"),(604,"polygon",-1,false,"d"),(1700,"numeric",-1,false,"i"),
   (2249,"record",-1,false,"d"),(2277,"anyarray",-1,false,"d")].map fun (oid,n,len,v,a) =>
    ⟨oid,"pg_catalog",n,if oid ≥ 2200 then "p" else "b",true,true,true,true,none,false,len,v,a⟩

private def base : State :=
  ⟨⟨true,path,path,types.map (·.name),[],types,[],[],[],[],none⟩,["public"],[],[],[],some path⟩

private def estimator (join : Bool) (oid : Nat) (name : Name) : ConversionContract.Proc :=
  ⟨oid,"pg_catalog",name,if join then [2281,26,2281,21,2281] else [2281,26,2281,23],
    701,"f",false,"s",true,true,true⟩

private def operatorState (id : OperatorIdentity DataType) (opts : List EstimatorSetting) : Option State := do
  guard (id.ref.schema.all (· == "public") && id.right.isSome)
  let (l,r) ← operandIds base id
  let fn ← match l,r with
    | 0,23 => some 1251 | 23,23 => some 65 | 23,20 => some 852
    | 16,16 => some 60 | 20,20 => some 467 | 600,604 => some 1429
    | 2249,2249 => some 2981 | _,_ => none
  let sels := [estimator false 101 "eqsel",estimator true 105 "eqjoinsel",
               estimator false 1302 "contsel",estimator true 1303 "contjoinsel"]
  let names := sels.map (·.name)
  let refs := opts.filterMap (·.function)
  guard (opts.isEmpty || ((l,r) == (16,16) && (opts.map (·.name)).Nodup &&
    refs.all (fun ref => ref.schema.all (fun ns => path.contains ns) &&
      (names.contains ref.name || !InitialCatalog.routineNames.contains ref.name))))
  let op : Row := ⟨16384,"public",id.ref.name,l,r,if l == 0 then 23 else 16,fn,0,0,
    if l == 16 then 101 else 0,if l == 16 then 105 else 0,false,false,true,false,false⟩
  return {base with
    closedOperators := [id.ref.name],operators := [op],
    catalog := {base.catalog with closedFunctions := (names ++ refs.map (·.name)).eraseDups,functions := sels}}

private def aggregateState (w : WrittenAggregateIdentity) : Option State := do
  let [n] := w.path | none
  guard (!InitialCatalog.routineNames.contains n && w.ordered.isNone)
  let args ← w.direct.mapM fun a => do
    let .named ty := a.type | none
    guard (!ty.setOf && ty.base.modifierValues.isEmpty && [.input,.variadic,.unspecified].contains a.mode)
    typeId base ty.lookupType
  guard ([[],[23],[1700],[2277]].contains args)
  let p : ConversionContract.Proc := ⟨16384,"public",n,args,23,"a",false,"i",true,true,false⟩
  return {base with
    aggregates := [⟨p.oid,"n",0,false,false⟩],
    catalog := {base.catalog with closedFunctions := [n],functions := [p]}}

private def seed : Cmd → Option State
  | .alter id xs => operatorState id xs
  | .alterDefinition w => do operatorState (← writtenIdentity base w.target) (← writtenSettings w)
  | .dropOperators false _ [id] => operatorState id []
  | .dropAggregates false _ [id] => aggregateState (asWrittenAggregate id)
  | .dropAggregateDefinitions false _ [id] => aggregateState id
  | _ => none

structure Report where
  issue : Option String
  json : Json
  unchanged : Bool

private def project (s : State) := Json.mkObj [
  ("operators",toJson s.operators),("aggregates",toJson s.aggregates),
  ("procedures",toJson (s.catalog.functions.filter (·.kind == "a")))]

private def result (s out : State) (issue : Option String) (fresh : Bool) : Report :=
  ⟨issue,Json.mkObj [("sqlstate",toJson issue),("fresh",toJson fresh),
    ("before",project s),("after",project out)],s == out⟩

def check? (source : String) (cmd : Cmd) : Option Report := do
  guard (IndexContract.Lookup.compact source)
  let .ok obj := Json.parse source >>= Json.getObj? | none
  guard (obj.get? "tables" == some (.arr #[]))
  let initial ← InitialCatalog.Objects.evaluate (.operatorObject cmd)
  match initial with
  | .ok r =>
    guard r.skipped
    match cmd with
    | .dropOperators true _ [_] | .dropAggregates true _ [_] =>
      return result base base none true
    | _ => none
  | .error code =>
    if code != "42883" then return result base base (some code) true
    let some s := seed cmd | return result base base (some code) true
    match check (some s) cmd with
    | .ok c => return result s c.after none false
    | .error (.invalid d) =>
      if d.code == "operator_object.option" then return result s s (some "42601") false
      guard (d.code.startsWith "postgresql.")
      return result s s (some (d.code.dropPrefix "postgresql.").toString) false
    | _ => none

end SQLean.OperatorObjectContract.Transitions
