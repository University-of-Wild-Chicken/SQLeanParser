import SQLean.RoutineContract.Checker
import SQLean.InitialCatalog.SystemRelations
import Lean.Data.Json

/-! SQL-language function arguments with a registered composite row identity.
The static scope identifies attributes by input position and field. It never
uses a table row's NOT NULL flags as constraints on a composite argument. -/
namespace SQLean.RoutineContract.CompositeArguments
open Advanced SelectContract

structure Row where
  identity : RelationIdentity
  columns : List OutputColumn
  deriving DecidableEq

private def stock? (schema : Option Name) (name : Name) : Option Row := do
  let owner := schema.getD "pg_catalog"
  let inventory ← match owner with
    | "pg_catalog" => some (InitialCatalog.SystemRelations.descriptors ++
        PgCatalogContract.relations.map fun r => ⟨r.name, r.kind, r.fields⟩)
    | "information_schema" => some InitialCatalog.SystemRelations.informationViews
    | _ => none
  let [desc] := inventory.filter (·.name == name) | none
  let fields := desc.fields.map fun f => (⟨f.name, ⟨f.base,true⟩, f.collation⟩ : OutputColumn)
  return ⟨⟨some owner,name⟩, fields⟩

private def supplied? (catalog : Catalog) (schema : Option Name) (name : Name) : Option Row := do
  guard (schema.isSome || !InitialCatalog.catalogNames.contains name)
  let [table] := catalog.filter (·.matchesReference name schema) | none
  guard (table.schema.all fun ns => exactIdentifier ns && ns != "pg_catalog" && ns != "information_schema")
  let columns ← PLpgSQL.tableRow? catalog schema name
  return ⟨table.identity,columns⟩

def resolveRow? (stock : Bool) (catalog : Catalog) (arg : RoutineArgument) : Option Row := do
  guard (arg.mode == .input && (routineType arg.type).isNone)
  let ⟨.named schema name,[]⟩ := arg.type | none
  guard (exactIdentifier name && schema.all exactIdentifier)
  let row ← if stock then stock? schema name else supplied? catalog schema name
  guard (!row.columns.isEmpty && row.columns.length ≤ 1600 &&
    row.columns.all (fun f => exactIdentifier f.name) && decide (row.columns.map OutputColumn.name).Nodup)
  return row

def resultRow? (stock : Bool) (catalog : Catalog) : RoutineResult → Option Row
  | .scalar t | .setOf t => resolveRow? stock catalog ⟨none,t,.input⟩
  | _ => none

structure Input where
  position : Nat
  name : Option Name
  row : Option Row
  fields : List OutputColumn

def inputs? (stock : Bool) (catalog : Catalog) (r : Routine) : Option (List Input) := do
  guard (r.schema.all (· == "public") && !r.replace && r.properties.isEmpty && r.defaults.isEmpty &&
    r.arguments.all (·.mode == .input) && !hasPolySignature r && bodyAccessSupported r &&
    (r.result matches .scalar _ | .setOf _) &&
    headerSupportedWith r (fun arg => (resolveRow? stock catalog arg).isSome)
      (resultRow? stock catalog r.result).isSome)
  let xs ← r.arguments.zipIdx.mapM fun (arg,i) => do
    if let some t := routineType arg.type then
      return (⟨i+1,arg.name,none,[⟨"value",⟨t,true⟩,t.defaultCollation⟩]⟩ : Input)
    let row ← resolveRow? stock catalog arg
    -- SQL-function qualification takes precedence over an argument of the same name.
    guard (arg.name != some r.name)
    return ⟨i+1,arg.name,some row,row.columns⟩
  guard (xs.any (·.row.isSome))
  return xs

def fieldScope (inputs : List Input) : Scope :=
  inputs.foldl (fun scope x => scope.append (.ofOutput (toString x.position) x.fields)) .empty

def lookup? (inputs : List Input) (arg : Advanced.Expr) : Option Input := do
  let [input] := inputs.filter (fun i => match arg with
    | .parameter (.numbered n) => n == i.position
    | .column none name none => i.name == some name
    | _ => false) | none
  return input

private def reference? (inputs : List Input) (arg : Advanced.Expr) (field : Option Name) :
    Option Advanced.Expr := do
  let input ← lookup? inputs arg
  guard (field.isSome == input.row.isSome)
  -- information_schema columns may be domains. Their row identity
  -- suffices for a signature but their base type loses nominal identity.
  guard (input.row.all (·.identity.schema != some "information_schema"))
  let key := field.getD "value"
  guard (input.fields.any (·.name == key))
  return .column (some (toString input.position)) key

/-- This lowering introduces only fully qualified references, never a
fallback to an unrelated scalar parameter or a same-named function. -/
def bind? (inputs : List Input) : Advanced.Expr → Option Advanced.Expr
  | .literal v => some (.literal v)
  | .decimal n => some (.decimal n)
  | .null => some .null
  | .parameter p => reference? inputs (.parameter p) none
  | .column none n none => reference? inputs (.column none n) none
  | .column (some n) field none => reference? inputs (.column none n) (some field)
  | .fieldSelect base field => reference? inputs base (some field)
  | .binary op l r => return .binary op (← bind? inputs l) (← bind? inputs r)
  | .concat l r => return .concat (← bind? inputs l) (← bind? inputs r)
  | .unary op e => return .unary op (← bind? inputs e)
  | .isNull e neg => return .isNull (← bind? inputs e) neg
  | _ => none

def projection? : RoutineBody → Option Advanced.Expr
  | .directReturn e | .atomic [] (some e) => some e
  | .quoted [.query ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],
      false,[],none,none,[],false⟩] => if alias.all exactIdentifier then some e else none
  | _ => none

def result? : RoutineResult → Option ScalarType
  | .scalar t | .setOf t => routineType t
  | _ => none

structure Projection (stock : Bool) (catalog : Catalog) (r : Routine) where
  environment : EnvironmentEvidence .basicV37 catalog []
  initial : stock = true → catalog.isEmpty = true
  inputs : List Input
  resolved : inputs? stock catalog r = some inputs
  original : Advanced.Expr
  syntaxWitness : projection? r.body = some original
  lowered : Advanced.Expr
  references : bind? inputs original = some lowered
  type : ExprType
  derivation : CollationDerivation
  typed : ExprValidCore NoSubqueries [] [] (fieldScope inputs) lowered type []
  collated : ExprCollationValidCore NoSubqueries .basicV37 [] [] (fieldScope inputs) lowered type derivation
  target : ScalarType
  declared : result? r.result = some target
  accepted : Bool
  coercion : fieldAssignment? (projectedType type).base target = some accepted

private def checkProjection? (stock : Bool) (catalog : Catalog) (r : Routine) : Option (Projection stock catalog r) := do
  if init : stock = true → catalog.isEmpty = true then
    let env ← (checkEnvironment .basicV37 catalog []).toOption
    match resolved : inputs? stock catalog r, syntaxWitness : projection? r.body, declared : result? r.result with
    | some xs, some expr, some target =>
      match refs : bind? xs expr with
      | some lowered =>
        let t ← (checkCompleteExprCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] (fieldScope xs) lowered).toOption
        if unused : t.uses = [] then
          match assign : fieldAssignment? (projectedType t.type).base target with
          | some answer =>
            return ⟨env.down,init,xs,resolved,expr,syntaxWitness,lowered,refs,t.type,t.derivation,
              unused ▸ t.valid,t.collationValid,target,declared,answer,assign⟩
          | none => none
        else none
      | none => none
    | _, _, _ => none
  else none

/-- A whole-row projection is nominal. Even a different named composite
with precisely the same fields requires a separate coercion rule. -/
structure Identity (stock : Bool) (catalog : Catalog) (r : Routine) where
  environment : EnvironmentEvidence .basicV37 catalog []
  initial : stock = true → catalog.isEmpty = true
  inputs : List Input
  resolved : inputs? stock catalog r = some inputs
  original : Advanced.Expr
  syntaxWitness : projection? r.body = some original
  selected : Input
  lookup : lookup? inputs original = some selected
  target : Row
  declared : resultRow? stock catalog r.result = some target
  same : selected.row = some target

inductive Certificate (stock : Bool) (catalog : Catalog) (r : Routine) where
  | projection (proof : Projection stock catalog r)
  | identity (proof : Identity stock catalog r)

def check? (stock : Bool) (catalog : Catalog) (r : Routine) : Option (Certificate stock catalog r) := do
  if let some p := checkProjection? stock catalog r then return .projection p
  if init : stock = true → catalog.isEmpty = true then
    match declared : resultRow? stock catalog r.result, resolved : inputs? stock catalog r,
        syntaxWitness : projection? r.body with
    | some target, some xs, some expr =>
      match bound : lookup? xs expr with
      | some selected =>
        if same : selected.row = some target then
          let env ← (checkEnvironment .basicV37 catalog []).toOption
          return .identity ⟨env.down,init,xs,resolved,expr,syntaxWitness,selected,bound,target,declared,same⟩
        else none
      | none => none
    | _, _, _ => none
  else none

def Certificate.accepted : Certificate stock catalog r → Bool
  | .projection p => p.accepted
  | .identity _ => true

def Certificate.report (c : Certificate stock catalog r) : List (String × Lean.Json) :=
  let (inputs,extra) := match c with
    | .projection p => (p.inputs,[])
    | .identity p => (p.inputs,[("compositeResult",Lean.Json.mkObj [
        ("inputPosition",Lean.toJson p.selected.position),
        ("schema",Lean.toJson p.target.identity.schema),("name",Lean.toJson p.target.identity.name),
        ("fields",Lean.toJson (p.target.columns.map OutputColumn.name))])])
  let rows := inputs.filterMap fun x => x.row.map fun row => Lean.Json.mkObj [
    ("position",Lean.toJson x.position),("argument",Lean.toJson x.name),
    ("schema",Lean.toJson row.identity.schema),("name",Lean.toJson row.identity.name),
    ("fields",Lean.toJson (row.columns.map OutputColumn.name))]
  [("stage",Lean.toJson "sql-body"),("compositeInputs",Lean.toJson rows)] ++ extra

def conditions := [
  "The row identities and field descriptors are complete and visible. Built-in casts and operators are unmodified and check_function_bodies is enabled.",
  "SQL-language definition analysis only. Creation privileges, absence of conflicting definitions, value-dependent cast errors and actual calls remain external."]

end SQLean.RoutineContract.CompositeArguments
