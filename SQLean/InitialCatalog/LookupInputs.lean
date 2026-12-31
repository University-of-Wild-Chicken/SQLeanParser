import SQLean.InitialCatalog.Query
import SQLean.ExplainSyntax
import SQLean.RenderContract.Admissibility
import SQLean.SelectContract.Spec

/-! Resolve casts, operators and calls after a checked expression prefix.
The positive rules conclude only that a result row can be described.
No identified object, generated value or function side effect is required. -/
namespace SQLean.InitialCatalog.LookupInputs
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-lookup-inputs-v0.1"

def conditions := ["The stock PostgreSQL 16.15 catalog supplies the initial role, type, relation, operator and function identities. Only parse analysis and the result descriptor are covered. Runtime privileges, side effects, object contents and function execution are external."]

private def int4 : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def coordinate : Advanced.Expr → Bool
  | .decimal s => match s.splitOn "." with
    | [a,b] => s.length ≤ 32 && a.toNat?.isSome && b.toNat?.isSome
    | _ => false
  | e => int4 e

private def point : Advanced.Expr → Bool
  | .call p [a,b] => builtinName p == some "point" && coordinate a && coordinate b
  | _ => false

private def box : Advanced.Expr → Bool
  | .call p [a,b] => builtinName p == some "box" && point a && point b
  | _ => false

private def geometryOperator (e : Advanced.Expr) : Option QueryLookup.Error := do
  let .pgScalar (.operatorCall op false) [a,.call p [.call c [b,r]]] := e | none
  guard (point a && point b && coordinate r && builtinName p == some "polygon" &&
    builtinName c == some "circle" && !op.symbol.isEmpty && op.symbol.utf8ByteSize ≤ 63 &&
    (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) && op.symbol != "!=" &&
    !stockOperatorNames.contains op.symbol)
  return .noOperator op.symbol

/-- FROM on the right of a cross join is transformed only after all rows
on the left have a common type. For EXISTS, also verify the outer target. -/
private def geometrySource (s : Advanced.Select) : Option QueryLookup.Error := do
  let (left,child) ← match s.source,s.items,s.whereClause with
    | some (.join .cross lhs (.derived q n [] true) .none),_,_
    | some (.join .cross lhs (.derived q n [] true) .comma),_,_ => do
      guard (TableNamespace.idOK n)
      pure (lhs,q)
    | some lhs,[.expression .countAll _],some (.exists q) => some (lhs,q)
    | _,_,_ => none
  let .derived ⟨.values rows,[],false,[],none,none,[],false⟩ rel [col] false := left | none
  guard ([rel,col].all TableNamespace.idOK && !rows.isEmpty)
  let matchesAll (f : Advanced.Expr → Bool) := rows.all fun xs => match xs with
    | [x] => f x
    | _ => false
  guard (matchesAll point || matchesAll box)
  let ⟨.select inner,[],false,_,_,_,[],_⟩ := child | none
  let some (.table n alias [] ns) := inner.source | none
  guard (TableNamespace.idOK n && alias.all TableNamespace.idOK &&
    ns.all (· == "pg_catalog") && !relationNames.contains n)
  return .noRelation n

/-- PostgreSQL first resolves the cast target, then transforms its
operand. The known outer float type and a homogeneous bit-valued CTE
leave the intermediate destination as the first unresolved name. -/
private def bitCasts (cte : Advanced.CTE) (s : Advanced.Select) : Option QueryLookup.Error := do
  let [col] := cte.columns | none
  let ⟨.values rows,[],false,[],none,none,[],false⟩ := cte.query | none
  guard (!rows.isEmpty && !cte.options.traversal && [cte.name,col].all TableNamespace.idOK)
  for row in rows do
    let [.pgScalar (.bitLiteral true digits) []] := row | none
    guard (!digits.isEmpty && digits.length ≤ 16 &&
      digits.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))
  let some (.derived child alias [] false) := s.source | none
  let ⟨.select ⟨[.expression (.cast target ⟨.named outer finalName,[]⟩) label],
      some (.table n none [] none),none,[],none,false,[]⟩,[],false,[],none,off,[],_⟩ := child | none
  guard (TableNamespace.idOK alias && label.all TableNamespace.idOK && n == cte.name &&
    off.all int4 && outer.all (· == "pg_catalog") && ["float4","float8"].contains finalName)
  let .cast (.cast x ⟨k,[]⟩) ⟨.named ns t,[]⟩ := target | none
  guard (x == .column none col && (k == .int || k == .bigInt) && ns.all (· == "pg_catalog") &&
    TableNamespace.idOK t && !(← hasType? ns t))
  return .noType t

private def enumCast : Advanced.Expr → Option QueryLookup.Error
  | .caseExpr (some (.cast (.literal (.text _)) ⟨.text,[]⟩)) [(.literal (.text _),
      .concat (.array xs) (.cast (.call p [.cast .null ⟨.named ns t,[]⟩]) ⟨.array .text,[]⟩))] _ => do
    guard (!xs.isEmpty && xs.all (· matches .literal (.text _)) && builtinName p == some "enum_range" &&
      ns.all (· == "pg_catalog") && TableNamespace.idOK t && !(← hasType? ns t))
    return .noType t
  | _ => none

/-- The random() product is float8. The cast makes chr's argument and
both generator endpoints int4. string_agg(text, text) returns one row. -/
private def generatorEnd : Advanced.Expr → Bool
  | .cast (.binary .add a (.binary .mul b (.call p []))) ⟨.int,[]⟩ =>
    int4 a && int4 b && builtinName p == some "random"
  | x => int4 x

private def textSubquery (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.expression (.call f [.call g [.binary .add k
        (.cast (.binary .mul (.call p []) m) ⟨.int,[]⟩)],.literal (.text _)]) label],
      some (.rangeFunction (.call series [lo,hi]) alias [] _ false),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | return false
  return builtinName series == some "generate_series" && int4 lo && generatorEnd hi &&
    label.all TableNamespace.idOK && alias.all TableNamespace.idOK && int4 k && int4 m &&
    builtinName p == some "random" && builtinName g == some "chr" && builtinName f == some "string_agg"

private def missingCall : Advanced.Expr → Option QueryLookup.Error
  | .call path [a,.scalarQuery q,b,c] => do
    guard ([a,b,c].all int4 && textSubquery q)
    QueryLookup.callFailure path [a,.scalarQuery q,b,c] false
  | .call path (.cast (.literal (.text role)) ⟨.named ns "regrole",[]⟩ :: _) => do
    guard (builtinName path == some "makeaclitem" && ns.all (· == "pg_catalog") &&
      TableNamespace.idOK role && role.toList.head?.any Char.isAlpha &&
      role.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_' || c == '"') &&
      !roleNames.contains role)
    return .noRole role
  | _ => none

private def registeredClass : Advanced.Expr → Bool
  | .cast (.literal (.text raw)) ⟨.named ns "regclass",[]⟩ =>
    ns.all (· == "pg_catalog") && relationNames.contains raw
  | _ => false

private def output (n : Name) (t : ScalarType) : OutputColumn :=
  ⟨n,⟨t,true⟩,t.defaultCollation⟩

private def introspection : Advanced.SelectItem → Option OutputColumn
  | .expression (.call p (arg :: tail)) alias => do
    guard (alias.all TableNamespace.idOK && registeredClass arg)
    let n ← builtinName p
    let ty ← match n,tail with
      | "pg_get_function_arg_default",[i] => do guard (int4 i); pure ScalarType.text
      | "pg_stat_reset_single_table_counters",[] => some (.catalogAtom .voidResult)
      | _,_ => none
    return output (alias.getD n) ty
  | _ => none

/-- The address tuple consists of regclass, int4 or regclass, and int4.
int4 admits an implicit conversion to both regclass and oid. In the
mixed case PostgreSQL resolves the second VALUES column to regclass. -/
private def addressRows (cte : Advanced.CTE) : Bool := Id.run do
  let ⟨.values rows,[],false,[],none,none,[],false⟩ := cte.query | return false
  return !rows.isEmpty && rows.all fun row => match row with
    | [a,b,c] => registeredClass a && (int4 b || registeredClass b) && int4 c
    | _ => false

private def addressItem (args : List Advanced.Expr) : Advanced.SelectItem → Option OutputColumn
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    match e with
    | .call p xs =>
      guard (args == xs && builtinName p == some "pg_describe_object")
      return output (alias.getD "pg_describe_object") .text
    | .row [.call p xs] =>
      guard (args == xs && (builtinName p).any
        (fun n => ["pg_identify_object","pg_identify_object_as_address"].contains n))
      return output (alias.getD "row") (.catalogAtom .anonymousRecord)
    | _ => none
  | _ => none

private def addresses (cte : Advanced.CTE) (s : Advanced.Select) (orders : List Advanced.OrderBy) :
    Option (List OutputColumn) := do
  let some (.table n alias [] none) := s.source | none
  let cols := cte.columns
  guard (addressRows cte && TableNamespace.idOK n && n == cte.name && alias.all TableNamespace.idOK &&
    !cte.options.traversal && cols.length == 3 && cols.all TableNamespace.idOK && cols.Nodup &&
    !s.items.isEmpty && s.items.length + orders.length ≤ 1664 && s.whereClause.isNone &&
    !s.distinct && s.distinctOn.isEmpty && s.having.isNone && s.groupBy.isEmpty)
  let args := cols.map (fun k => Advanced.Expr.column (some (alias.getD n)) k)
  guard (orders.all fun o => o.direction.stock && args.contains o.expr)
  s.items.mapM (addressItem args)

/-- In a VALUES column a concrete text[] input fixes the target of all
remaining unknown string literals. Check each one with array_in rules. -/
private def addressArray : Advanced.Expr → Bool
  | .literal (.text raw) | .cast (.literal (.text raw)) ⟨.array .text,[]⟩ =>
    LiteralInput.classify (.array .text) raw == .accepted
  | _ => false

private def addressSeed (cte : Advanced.CTE) : Option (List OutputColumn) := do
  let ⟨.values rows,[],false,[],none,none,[],false⟩ := cte.query | none
  let [kind,names,args] := cte.columns | none
  guard (!cte.options.traversal && TableNamespace.idOK cte.name &&
    cte.columns.all TableNamespace.idOK && cte.columns.Nodup)
  let mut namesTyped := false
  let mut argsTyped := false
  for row in rows do
    let [.literal (.text _),ns,xs] := row | none
    guard (addressArray ns && addressArray xs)
    namesTyped := namesTyped || (ns matches .cast ..)
    argsTyped := argsTyped || (xs matches .cast ..)
  guard (namesTyped && argsTyped)
  return [output kind .text,output names (.array .text),output args (.array .text)]

private def addressField (scope : Scope) : Advanced.Expr → Option ScalarType
  | .column q n none => do
    let [col] := (scope.columns q).filter (·.name == n) | none
    return col.type.base
  | _ => none

/-- PostgreSQL OUT rows are named by pg_proc. Match the complete argument
types before introducing the row into the next lateral scope. -/
private def addressCall (scope : Scope) (p : List Name) (args : List Advanced.Expr) :
    Option (List OutputColumn) := do
  let n ← builtinName p
  let types ← args.mapM (addressField scope)
  let oid := ScalarType.catalogAtom .oid
  if n == "pg_get_object_address" then
    guard (types == [.text,.array .text,.array .text])
    return [output "classid" oid,output "objid" oid,output "objsubid" .int32]
  guard (types == [oid,oid,.int32])
  match n with
  | "pg_identify_object_as_address" =>
    return [output "type" .text,output "object_names" (.array .text),output "object_args" (.array .text)]
  | "pg_identify_object" => return ["type","schema","name","identity"].map (output · .text)
  | _ => none

private def addressScope (cte : Advanced.CTE) : Advanced.From → Option Scope
  | .table n alias [] none => do
    guard (n == cte.name && alias.all TableNamespace.idOK)
    return Scope.ofCTE n alias (← addressSeed cte)
  | .join .cross left (.rangeFunction (.call p args) alias cols _ false) .none
  | .join .cross left (.rangeFunction (.call p args) alias cols _ false) .comma => do
    let scope ← addressScope cte left
    let fields ← addressCall scope p args
    let n ← alias <|> builtinName p
    guard (TableNamespace.idOK n && (scope.matchingRelations n).isEmpty &&
      cols.all TableNamespace.idOK && decide (ColumnAliasesValid cols fields))
    return scope ++ Scope.ofFunction n alias.isSome (renameOutput cols fields)
  | _ => none

private def addressProjection (scope : Scope) : Advanced.SelectItem → Option (List OutputColumn)
  | .expression (.pgScalar .expressionStar [.call p args]) none => addressCall scope p args
  | .expression (.binary .eq (.row [.call a xs]) (.row [.call b ys])) label => do
    guard (label.all TableNamespace.idOK && builtinName a == some "pg_identify_object" &&
      builtinName b == some "pg_identify_object")
    let _ ← addressCall scope a xs
    let _ ← addressCall scope b ys
    return [output (label.getD "?column?") .bool]
  | _ => none

private def addressPipeline (cte : Advanced.CTE) (s : Advanced.Select) (orders : List Advanced.OrderBy) :
    Option (List OutputColumn) := do
  guard (!s.distinct && s.distinctOn.isEmpty && s.whereClause.isNone &&
    s.having.isNone && s.groupBy.isEmpty && !s.items.isEmpty)
  let scope ← addressScope cte (← s.source)
  let cols := (← s.items.mapM (addressProjection scope)).flatten
  guard (cols.length + orders.length ≤ 1664 && orders.all fun o =>
    o.direction.stock && (o.expr matches .column (some _) _ none) &&
    (addressField scope o.expr).any (fun t => t == .catalogAtom .oid || t == .int32))
  return cols

private abbrev Result := Except QueryLookup.Error (List OutputColumn)

private def query (q : Advanced.Query) : Option Result := do
  let ⟨.select s,ctes,false,orders,none,none,[],false⟩ := q | none
  let _ ← (RenderContract.inspectQuery q).toOption
  if let [cte] := ctes then
    if let some err := bitCasts cte s then return .error err
    return .ok (← addresses cte s orders <|> addressPipeline cte s orders)
  guard (ctes.isEmpty)
  if let some err := geometrySource s then return .error err
  guard (s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty && orders.isEmpty && !s.items.isEmpty && s.items.length ≤ 1664)
  let .expression first _ :: _ := s.items | none
  if let some err := geometryOperator first <|> enumCast first <|> missingCall first then return .error err
  return .ok (← s.items.mapM introspection)

/-- A non-recursive WITH child is transformed before the INSERT target.
The int4 range column, with optional unary minus, can be cast to text.
Name lookup of the nested scalar call precedes the aggregate signature. -/
private def insertChild (q : Advanced.Query) : Option QueryLookup.Error := do
  let ⟨.select ⟨[.expression (.call agg [.call path [.cast x ⟨.text,[]⟩],.literal (.text _)]) label],
      some (.rangeFunction (.call series [a,b]) alias [col] _ false),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | none
  let e := Advanced.Expr.column none col
  guard (builtinName agg == some "string_agg" && builtinName series == some "generate_series" &&
    int4 a && int4 b && TableNamespace.idOK col && alias.all TableNamespace.idOK &&
    label.all TableNamespace.idOK && (x == e || x == .unary .neg e))
  QueryLookup.callFailure path [.cast x ⟨.text,[]⟩] false

private def analyze : Advanced.Statement → Option Result
  | .withStatement ⟨false,[⟨n,[],_,.query q⟩],.insert _⟩ => do
    guard (TableNamespace.idOK n)
    return .error (← insertChild q)
  | .query q => query q
  | .explain opts q => do
    guard (decide (ExplainContract.OptionsValid opts))
    let .error err ← query q | none
    return .error err
  | _ => none

structure Decision (s : Advanced.Statement) where
  result : Except QueryLookup.Error (List OutputColumn)
  checked : analyze s = some result

def decide? (s : Advanced.Statement) : Option (Decision s) :=
  match h : analyze s with
  | none => none
  | some r => some ⟨r,h⟩

end SQLean.InitialCatalog.LookupInputs
