import SQLean.SuppliedIdentityPlan
import SQLean.InitialCatalog.Callable
import SQLean.CallableDefinitionContract.Checker
import SQLean.RoutineContract.TableCalls

/-! One installed ordinary aggregate over a supplied public table. Check
the definition against its support functions before matching the caller
to the resulting pg_proc and pg_aggregate signatures. -/
namespace SQLean.SuppliedAggregateSelect
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-aggregate-select-v0.1"

def conditions := [
  "PostgreSQL 16.15 with the stock pg_catalog before public. The supplied tables, optional SQL support function and one public aggregate are installed as declared, without other overloads, temporary shadowing, user casts or parser hooks.",
  "Stock privileges for definition and use, ordinary tables and no concurrent changes. Fresh procedure identifiers are symbolic allocation slots. Only the SELECT descriptor is certified. Values and arithmetic overflow depend on execution."]

private def available (tables : Catalog) (name : Name) : Bool :=
  RoutineContract.exactIdentifier name && !name.startsWith "_" &&
    !InitialCatalog.routineNames.contains name && !InitialCatalog.catalogNames.contains name &&
    !tables.any (·.name == name)

structure Inventory where
  snapshot : SuppliedAbsentCall.Snapshot
  sql : String

def inventory? (schema : String) : Option Inventory := do
  let doc ← (Json.parse schema).toOption
  let tables ← (doc.getObjVal? "tables").toOption
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  let sql ← (doc.getObjValAs? String "aggregateDefinition").toOption
  guard (doc == Json.mkObj [("tables",tables),("routineRegistry",reg),("aggregateDefinition",toJson sql)])
  let reduced := (Json.mkObj [("tables",tables),("routineRegistry",reg)]).compress
  let (snap,_) ← SuppliedIdentityPlan.inventory? reduced
  let defs ← (reg.getObjValAs? (List String) "definitions").toOption
  guard (defs.length ≤ 1 && reg == Json.mkObj [("searchPath",toJson ["public"]),("definitions",toJson defs)])
  for src in defs do
    let raw ← (PostgresGrammar.parse src).toOption
    guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
    let .routine r ← (Advanced.parse src).toOption | none
    guard (snap.registry.definitions == [r])
  return ⟨snap,sql⟩

private def input (i : Nat) : Advanced.Expr := .parameter (.numbered i)

/-- A strict immutable SQL transition receives the previous bigint
state followed by the two bigint inputs. The body is independently
checked by the ordinary routine checker. -/
def support (tables : Catalog) (agg : Name) (r : Routine) : Bool :=
  let ty : Advanced.DataType := ⟨.named none "int8",[]⟩
  let sum := Advanced.Expr.binary .add (.binary .add (input 1) (input 2)) (input 3)
  let query : Advanced.Query := {body := .select {items := [.expression sum none]}}
  available tables r.name && r.name != agg && r.schema == some "public" &&
    !r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments == List.replicate 3 ⟨none,ty,.input⟩ && r.result == .scalar ty &&
    r.properties == [.strict true,.volatility "immutable"] && r.body == .quoted [.query query]

/-- As in InitialCatalog.Callable, fresh OIDs are symbolic slots. The
public helper, if present, occupies the first slot before aggregate DDL. -/
def before (agg : Name) (helper : Option Name) : CallableDefinitionContract.State :=
  let s := InitialCatalog.Callable.initial
  let c := s.objects.catalog
  let added := helper.toList.map fun n =>
    (⟨16384,"public",n,[20,20,20],20,"f",false,"i",true,true,false⟩ : ConversionContract.Proc)
  let catalog := {c with
    functions := c.functions ++ added
    closedFunctions := (agg :: helper.toList ++ c.closedFunctions).eraseDups}
  {s with objects := {s.objects with catalog}
          strictFunctions := s.strictFunctions ++ added.map (·.oid)
          freshOids := s.freshOids.drop added.length}

inductive Prepared (inv : Inventory) (name : Name) : CallableDefinitionContract.State → Prop where
  | stock (empty : inv.snapshot.registry.definitions = []) : Prepared inv name (before name none)
  | helper (single : inv.snapshot.registry.definitions = [r])
      (exact : support inv.snapshot.tables name r = true)
      (typed : RoutineContract.Certificate .basicV37 inv.snapshot.tables r {}) :
      Prepared inv name (before name (some r.name))

private def prepare? (inv : Inventory) (name : Name) : Option {s // Prepared inv name s} := do
  match defs : inv.snapshot.registry.definitions with
  | [] => return ⟨_,.stock defs⟩
  | [r] =>
    if ok : support inv.snapshot.tables name r then
      let typed ← (RoutineContract.check .basicV37 inv.snapshot.tables r).toOption
      return ⟨_,.helper defs ok typed.down⟩
    none
  | _ => none

private def option (o : DefinitionOption) : Bool :=
  match o.name,o.value with
  | "sfunc",some (.name [_]) | "stype",some (.name [_]) |
    "finalfunc",some (.name [_]) | "parallel",some (.name [_]) |
    "basetype",some (.name [_]) | "basetype",some (.string "ANY") |
    "initcond",some (.string _) => true
  | _,_ => false

def ordinary (name : Name) : CallableDefinition → Bool
  | .aggregate false [n] decl opts =>
    let normalized := CallableDefinitionContract.aggregateOptions opts
    n == name && (normalized.map (·.name)).Nodup && normalized.all option &&
      match decl with
      | .legacy => true
      | .arguments direct none => direct.all fun a => a.name.isNone && a.mode == .unspecified
      | _ => false
  | _ => false

structure Site where
  name : Name
  star : Bool
  plan : RoutineContract.TableCalls.Plan

def site? (tables : Catalog) (q : Advanced.Query) : Option Site := do
  let ⟨.select ⟨[.expression e label],some src@(.table t none [] none),
    none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  let (n,star,args) ← match e with
    | .call [n] args => do
      guard (!args.isEmpty && args.length ≤ 2 && args.all fun a =>
        match a with
        | .column none k none => RoutineContract.exactIdentifier k
        | _ => false)
      pure (n,false,args)
    | .pgScalar (.quantifiedCall .star [n] [] []) [] => some (n,true,[])
    | _ => none
  guard (available tables n && label.all RoutineContract.exactIdentifier)
  return ⟨n,star,⟨[],[],args,label.getD n,t,src,[]⟩⟩

private def oid? (c : OutputColumn) : Option Nat :=
  match c.type.base with
  | .int32 => some 23
  | .int64 => some 20
  | _ => none

structure Result where
  proc : ConversionContract.Proc
  row : CallableDefinitionContract.AggregateRow
  trans : ConversionContract.Proc
  actual : List Nat
  base : ScalarType

/-- Distinguish * from a one-input aggregate accepting the pseudo-type
"any". Legacy BASETYPE = 'ANY' has zero inputs. No implicit widening
or call by an empty parenthesized argument list is inferred here. -/
def resolve? (state : CallableDefinitionContract.State) (site : Site) (cols : List OutputColumn) :
    Option Result := do
  let actual ← cols.mapM oid?
  let [p] := state.objects.catalog.functions.filter (fun f => f.schema == "public" && f.name == site.name) | none
  let [effect] := state.objects.aggregates | none
  let [a] := state.aggregateRows | none
  guard (p.kind == "a" && p.executable && !p.setResult && effect.oid == p.oid && a.oid == p.oid &&
    effect.kind == "n" && effect.directCount == 0 && a.variadic == 0 && a.combine == 0 &&
    a.argumentNames.all Option.isNone && !a.finalExtra)
  let f ← state.objects.catalog.functions.find? (·.oid == a.trans)
  let helper := (state.objects.catalog.functions.filter (fun g => g.schema == "public" && g.kind == "f"))
  let base ← match site.star,p.args,actual,a.stateType,a.trans,a.finalFn,p.result,a.initial with
    | false,[23],[23],1016,1963,1964,1700,some "{0,0}" => pure (ScalarType.numeric [])
    | false,[23],[23],23,177,0,23,some "0" => pure ScalarType.int32
    | false,[2276],[23],20,2804,0,20,some "0" => pure ScalarType.int64
    | true,[],[],20,1219,0,20,some "0" => pure ScalarType.int64
    | false,[20,20],[20,20],20,_,0,20,some "0" => do
      guard (f.schema == "public" && helper == [f])
      pure ScalarType.int64
    | _,_,_,_,_,_,_,_ => none
  guard (f.schema == "public" || helper.isEmpty)
  return ⟨p,a,f,actual,base⟩

structure Certificate (schema : String) (q : Advanced.Query) where
  inv : Inventory
  supplied : inventory? schema = some inv
  site : Site
  syntaxSite : site? inv.snapshot.tables q = some site
  raw : PostgresGrammar.Parsed inv.sql
  reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none
  cmd : CallableDefinition
  parsed : Advanced.parse inv.sql = .ok (.callableDefinition cmd)
  simple : ordinary site.name cmd = true
  state : CallableDefinitionContract.State
  ready : Prepared inv site.name state
  created : CallableDefinitionContract.Certificate (some state) cmd
  args : RoutineContract.TableCalls.Row .basicV37 inv.snapshot.tables site.plan
  result : Result
  matchesCall : resolve? created.after site args.cols = some result

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match supplied : inventory? schema with
  | none => none
  | some inv =>
    match caller : site? inv.snapshot.tables q with
    | none => none
    | some site =>
      let raw ← (PostgresGrammar.parse inv.sql).toOption
      if reductions : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none then
        match parsed : Advanced.parse inv.sql with
        | .ok (.callableDefinition cmd) =>
          if plain : ordinary site.name cmd then
            let state ← prepare? inv site.name
            let created ← (CallableDefinitionContract.check (some state.val) cmd).toOption
            let args ← RoutineContract.TableCalls.row? .basicV37 inv.snapshot.tables site.plan
            match result : resolve? created.after site args.cols with
            | some r => return ⟨inv,supplied,site,caller,raw,reductions,cmd,parsed,plain,
                state.val,state.property,created,args,r,result⟩
            | none => none
          none
        | _ => none
      none

def Certificate.output (c : Certificate schema q) : OutputColumn :=
  ⟨c.site.plan.title,⟨c.result.base,true⟩,none⟩

def Certificate.fields (c : Certificate schema q) : List (String × Json) :=
  let r := c.result
  [("installedAggregate",Json.mkObj [
    ("schema",toJson r.proc.schema),("name",toJson r.proc.name),
    ("inputOids",toJson r.proc.args),("actualOids",toJson r.actual),
    ("resultOid",toJson r.proc.result),("stateOid",toJson r.row.stateType),
    ("transitionName",toJson [r.trans.schema,r.trans.name]),
    ("transitionOid",if r.trans.schema == "public" then Json.null else toJson r.trans.oid),
    ("finalOid",toJson r.row.finalFn),("star",toJson c.site.star)])]

end SQLean.SuppliedAggregateSelect
