import SQLean.InitialCatalog.Query
import SQLean.InitialCatalog.SearchNames
import SQLean.InitialCatalog.SearchStock
import SQLean.InitialCatalog.FunctionInventory
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.PostgresGrammar.TypedModes.SystemTypes
import SQLean.SelectContract.StockOperators
import SQLean.SelectContract.Spec

/-! Registry constants in closed query expressions. This judgment is for
Parse and Describe. It never evaluates a function, a predicate or a cast
of a previously typed string. In particular a CTE is a query name, and
creates no pg_class or pg_type entry for a registry input to find. -/
namespace SQLean.InitialCatalog.RegistryInputs
open Advanced SelectContract

def conditions : List String :=
  ["Independent PostgreSQL 16.15 UTF8 session in postgres with stock pg_catalog, default search path, empty public, stock roles including bootstrap user sqlean_test, and no temporary objects.",
   "Only parse analysis and result column identities are checked. Conversions of typed expressions, function execution and row values remain external."]

private abbrev Check := Except (Option String)
private abbrev Fields := List (String × Nat)
private def outside : Check α := .error none
private def reject (state : String) : Check α := .error (some state)
private def need (b : Bool) : Check Unit := unless b do throw none
private def requireSome : Option α → Check α
  | none => outside
  | some x => .ok x

private def plain (n : String) : Bool :=
  TableNamespace.idOK n && n.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    n.toList.all (fun c => c.isAlphanum || c == '_' || c == '$')

/-- Split only components for which qualification is unambiguous. A
quoted component retains its case. Delimiters inside quotes, escapes,
truncation and non-ASCII case conversion need other rules. -/
private def component (n : String) : Option String := do
  if n.startsWith "\"" && n.endsWith "\"" then
    let inner := ((n.drop 1).dropEnd 1).toString
    guard (plain inner)
    return inner
  guard (plain n)
  return n.toLower

private def qualified (s : String) : Option (List String) :=
  (s.splitOn ".").mapM component

private def stockRelation (name : Name) : Check Unit :=
  if relationNames.contains name then .ok () else reject "42P01"

private theorem stockRelation_found (h : stockRelation n = .ok ()) : n ∈ relationNames := by
  by_cases found : n ∈ relationNames
  · exact found
  · simp [stockRelation,found,reject] at h

private theorem stockRelation_absent (h : stockRelation n = reject "42P01") : n ∉ relationNames := by
  intro found
  simp [stockRelation,found,reject] at h

private def relation (raw : String) : Check Unit := do
  let parts ← requireSome (qualified raw)
  let path ← match parts with
    | [db,ns,n] => do
      if db != "postgres" then reject "0A000" else pure [ns,n]
    | _ => pure parts
  match path with
  | [n] | ["pg_catalog",n] => stockRelation n
  | [ns,_] =>
    need (ns == "public" || ns == "pg_temp" || unknownSchema ns)
    reject "42P01"
  | _ => outside

private def role (raw : String) : Check Unit := do
  -- A double quote within an unquoted token is part of the role name.
  -- Only a leading quote can start a delimited component.
  let n ← match component raw with
    | some name => pure name
    | none => do
      let [l,r] := raw.splitOn "\"" | outside
      need (plain l && plain r && TableNamespace.idOK raw)
      pure raw.toLower
  if !roleNames.contains n then reject "42704"

private def typeTarget (ns : Option Name) (n : Name) (arr : Bool) : Option Name :=
  if arr then PostgresGrammar.TypedModes.SystemTypes.array? (ns.getD "pg_catalog") n
  else some n

/-- Registry input needs a visible type identity, even for a view row
type whose OID depends on initdb. Array input additionally needs the
typarray edge. Only cast targets and pg_proc keys need the numeric OID. -/
private def typeIdentity (ns : Option Name) (n : Name) (arr : Bool) :
    Check {id : NominalContract.Identity // hasType? ns n = some true ∧
      id.schema = ns.getD "pg_catalog" ∧ typeTarget ns n arr = some id.name} := do
  need (TableNamespace.idOK n && ns.all TableNamespace.idOK)
  if ns.any (fun s => s == "pg_temp" || unknownSchema s) then return ← reject "3F000"
  match found : hasType? ns n with
  | none => outside
  | some false => reject "42704"
  | some true =>
    match target : typeTarget ns n arr with
    | none => reject "42704"
    | some t => return ⟨⟨ns.getD "pg_catalog",t⟩,found,rfl,target⟩

private def namedType (ns : Option Name) (n : Name) (arr : Bool) : Check Nat := do
  let id ← typeIdentity ns n arr
  requireSome (PostgresGrammar.TypedModes.SystemTypes.oid? id.val)

private def target (t : Advanced.DataType) : Check Nat := do
  need t.modifiers.isEmpty
  let (base,arr) := match t.name with
    | .array elem => (elem,true)
    | elem => (elem,false)
  match base with
  | .named ns n => namedType ns n arr
  | .text | .int | .smallInt | .bigInt | .bool | .name | .real | .doublePrecision | .numeric =>
    namedType none (typeNameLabel base) arr
  | _ => outside

/-- Unmodified SQL type productions. Only a complete, unquoted,
unqualified spelling can take this route. In particular CHAR denotes
bpchar while "char" and pg_catalog.char denote the internal type. -/
private def systemAlias : String → Option Name
  | "int" | "integer" => some "int4"
  | "smallint" => some "int2"
  | "bigint" => some "int8"
  | "boolean" => some "bool"
  | "real" => some "float4"
  | "double precision" | "float" => some "float8"
  | "numeric" | "dec" | "decimal" => some "numeric"
  | "char" | "character" | "nchar" | "national char" | "national character" => some "bpchar"
  | "varchar" | "char varying" | "character varying" | "nchar varying"
  | "national char varying" | "national character varying" => some "varchar"
  | "bit" => some "bit"
  | "bit varying" => some "varbit"
  | "time" | "time without time zone" => some "time"
  | "time with time zone" => some "timetz"
  | "timestamp" | "timestamp without time zone" => some "timestamp"
  | "timestamp with time zone" => some "timestamptz"
  | "interval" => some "interval"
  | _ => none

/-- A nonempty list of PostgreSQL array bounds follows one typarray
edge, regardless of rank. SQL-standard ARRAY allows one explicit size. -/
private def typeShape (raw : String) : Option (String × Bool) := do
  let head :: bounds := raw.splitOn "[" | none
  let s := head.trimAscii.toString
  let sqlArray := s.toLower.endsWith " array"
  let base := if sqlArray then (s.dropEnd 6).trimAscii.toString else s
  guard (!sqlArray || bounds.length ≤ 1)
  for suffix in bounds do
    let tail := suffix.trimAscii.toString
    guard (tail.endsWith "]")
    let n := (tail.dropEnd 1).trimAscii.toString
    if sqlArray || !n.isEmpty then
      guard (n.length ≤ 10 && n.toNat?.any (· ≤ 2147483647))
  return (base,sqlArray || !bounds.isEmpty)

/-- GenericType starts with a type_function_name and continues with
ColLabel components. Only the first token has keyword restrictions.
A quoted component is an identifier regardless of its spelling. -/
private def typePath (base : String) : Check (List Name) := do
  let head :: rest := (base.splitOn ".").map (·.trimAscii.toString) | outside
  let first ← requireSome (component head)
  let attrs ← requireSome (rest.mapM component)
  need (attrs.length ≤ 2)
  -- The complete special type productions have already been tried.
  -- A reserved or column-name keyword cannot head this GenericType.
  if !head.startsWith "\"" then
    if let some k := PostgresGrammar.Generated.keyword first then
      if k.category == "RESERVED_KEYWORD" || k.category == "COL_NAME_KEYWORD" then
        return ← reject "42601"
  return first :: attrs

private def typeInput (raw : String) : Check NominalContract.Identity := do
  let (base,arr) ← requireSome (typeShape raw)
  if let some n := systemAlias base.toLower then
    return (← typeIdentity none n arr).val
  match ← typePath base with
  | [name] => return (← typeIdentity none name arr).val
  | [schema,name] => return (← typeIdentity (some schema) name arr).val
  | [db,schema,name] =>
    if db != "postgres" then return ← reject "0A000"
    return (← typeIdentity (some schema) name arr).val
  | _ => outside

/-- regtypein also accepts the InvalidOid marker and decimal OIDs
without a lookup. Keep leading-zero spellings outside this rule because
the OID input function may read them in octal. -/
private def regtype (raw : String) : Check Unit := do
  if raw == "-" || raw == "0" then return ()
  if !raw.isEmpty && raw.toList.all Char.isDigit then
    need (!raw.startsWith "0")
    if raw.length > 10 || raw.toNat?.any (· > 4294967295) then return ← reject "22003"
    return ()
  let _ ← typeInput raw
  return ()

private def signature (raw : String) : Check (String × List Nat) := do
  need (raw.endsWith ")")
  let [fn,body] := (raw.dropEnd 1).toString.splitOn "(" | outside
  let args := if body.trimAscii.isEmpty then [] else body.splitOn ","
  need (args.length ≤ 100)
  let inputs ← args.mapM fun arg => do
    requireSome (PostgresGrammar.TypedModes.SystemTypes.oid? (← typeInput arg))
  return (fn.trimAscii.toString,inputs)

/-- Exact pg_proc identities omitted by the unique-arity function inventory.
These rows are also checked by the isolation catalog and TOAST gates.
Only existing keys are evidence here. Missing overloads stay open. -/
private def extraProcedures : List (Name × List Nat × Nat) :=
  [("int8",[23],481), ("numeric",[23],1740), ("age",[28],1181), ("textin",[2275],46)]

private def hasSignature (name : Name) (args : List Nat) : Bool := Id.run do
  if FunctionInventory.signatures.any (fun f => f.name == name && f.inputs == args) then return true
  if extraProcedures.any (fun (n,ins,_) => name == n && args == ins) then return true
  -- These scalar overloads have concrete, non-polymorphic input keys.
  if ["length","lower","upper"].contains name then
    let some inputs := args.mapM FunctionInventory.scalar | return false
    return (functionCatalog name).any (·.inputs == inputs)
  return false

private def procedure (raw : String) : Check Unit := do
  -- Resolve all argument types even if the routine name itself is absent.
  let (fn,args) ← signature raw
  match ← requireSome (qualified fn) with
  | ["public",_] => reject "42883"
  | [n] | ["pg_catalog",n] =>
    if !routineNames.contains n then return ← reject "42883"
    need (hasSignature n args)
  | _ => outside

private def operatorInput (raw : String) : Check Unit := do
  let (fn,args) ← signature raw
  let symbol ← match fn.splitOn "." with
    | [op] | ["pg_catalog",op] => pure op
    | _ => outside
  need (args.length == 2)
  let inputs ← requireSome (args.mapM FunctionInventory.scalar)
  need ((exactOperatorCatalog symbol).any (·.inputs == inputs))

/-- Both search registry inputs accept a special marker or a pure digit
string without consulting a catalog. Apply oidin only to the original,
untrimmed spelling. In particular an octal prefix is significant. -/
private def searchInput (dictionary : Bool) (raw : String) : Check Unit := do
  need (raw.utf8ByteSize ≤ 4096 && !raw.contains (Char.ofNat 0))
  if raw == "-" then return ()
  if !raw.isEmpty && raw.toList.all Char.isDigit then
    match LiteralInput.classify (.catalogAtom .oid) raw with
    | .accepted => return ()
    | .refused code => return ← reject code
    | .outside => return ← outside
  let objects := if dictionary then SearchStock.dictionaries else SearchStock.configurations
  match SearchNames.lookup (objects.map Prod.fst) raw with
  | .ok _ => pure ()
  | .error code => reject code

private def registry (dest : Nat) (raw : String) : Check Unit := do
  match dest with
  | 2205 => relation raw
  | 2206 => regtype raw
  | 2202 => procedure raw
  | 2204 => operatorInput raw
  | 4096 => role raw
  | 3734 => searchInput false raw
  | 3769 => searchInput true raw
  | 2210 =>
    -- Array input requires a brace or explicit dimensions before any
    -- element can be passed to regclassin.
    let s := raw.trimAscii.toString
    if !s.startsWith "{" && !s.startsWith "[" then reject "22P02" else outside
  | _ => outside

private def registryOid (n : Nat) := [2202,2204,2205,2206,3734,3769,4096].contains n

private def convert (arg : Advanced.Expr) (dest source : Nat) : Check Nat := do
  need (dest != 705)
  if source == dest then return dest
  if arg == .null then
    -- Ordinary scalar inputs and fixed catalog composites. Avoid assuming
    -- arbitrary pseudo-types have working input functions.
    need ((FunctionInventory.scalar dest).isSome && ![2249,2278].contains dest ||
      [71,75,81,83,650,1790,2210].contains dest || registryOid dest)
    return dest
  if let .literal (.text raw) := arg then
    if dest != 25 then registry dest raw
    return dest
  -- TEXT has already acquired its own type. A later explicit I/O cast
  -- constructs an expression at parse time, without reading the registry.
  need ((source == 25 && registryOid dest) || (registryOid source && dest == 26) ||
    (source == 26 && (registryOid dest || [20,23].contains dest)) ||
    ([21,23].contains source && dest == 20))
  return dest

private def cast (arg : Advanced.Expr) (dest source : Check Nat) : Check Nat := do
  let toOid ← dest
  let fromOid ← source
  convert arg toOid fromOid

private theorem cast_target_first (e : Advanced.Expr) (failure : Option String) (source : Check Nat) :
    cast e (.error failure) source = .error failure := by rfl

private theorem cast_source_before_input (e : Advanced.Expr) (dest : Nat) (failure : Option String) :
    cast e (.ok dest) (.error failure) = .error failure := by rfl

/-- Transform all arguments before overload selection. Only the selected
registry slot receives the dictionary or configuration input function.
The query passed to ts_headline must itself have been typed beforehand. -/
private def searchCall (name : Name) (args : List Advanced.Expr) (ids : List Nat) : Check Nat := do
  let arg :: _ := args | outside
  let first :: rest := ids | outside
  let dest := if name == "ts_lexize" then 3769 else 3734
  need (first == 705 || first == dest)
  let text := fun n => n == 705 || n == 25
  match rest with
  | [doc] => need (name != "ts_headline" && text doc)
  | [doc,3615] => need (name == "ts_headline" && text doc)
  | [doc,3615,options] => need (name == "ts_headline" && text doc && text options)
  | _ => return ← outside
  let actual ← requireSome (ids.mapM fun id => do
    if id == 705 then return ScalarInput.unknown true
    return ScalarInput.known ⟨← FunctionInventory.scalar id,true⟩)
  let selected ← requireSome (scalarCallOverload name actual)
  let expected := dest :: rest.map fun id => if id == 705 then 25 else id
  need (expected.mapM FunctionInventory.scalar == some selected.inputs)
  let output ← requireSome ([25,1009,3614,3615].find? fun id =>
    FunctionInventory.scalar id == some selected.output)
  let _ ← convert arg dest first
  return output

private def call (path : List Name) (args : List Advanced.Expr) (ids : List Nat) : Check Nat := do
  need (path.all TableNamespace.idOK && args.length ≤ 100)
  if let some (.noRoutine _) := QueryLookup.callFailure path args false then
    -- An unqualified unary call on a composite can be a field projection.
    need (ids.all fun n => ![71,75,81,83].contains n)
    return ← reject "42883"
  let name ← requireSome (builtinName path)
  if ["ts_lexize","to_tsquery","plainto_tsquery","phraseto_tsquery","websearch_to_tsquery",
      "to_tsvector","ts_headline"].contains name then
    return ← searchCall name args ids
  need (["pg_my_temp_schema","pg_relation_filenode","pg_function_is_visible",
    "pg_get_function_result"].contains name)
  let inputs := if ["pg_function_is_visible","pg_get_function_result"].contains name then
    ids.map (fun n => if registryOid n then 26 else n) else ids
  let f ← requireSome (FunctionInventory.signatures.find? (fun f => f.name == name && f.inputs == inputs))
  need (!f.returnsSet && f.outputs.isEmpty)
  return f.result

private def expression : Nat → Advanced.Expr → Check Nat
  | 0,_ => outside
  | fuel+1,e => do
    let visit := expression fuel
    match e with
    | .literal (.int n) => need (n ≤ 2147483647); return 23
    | .literal (.bool _) => return 16
    | .literal (.text _) | .null => return 705
    | .cast arg t => cast arg (target t) (visit arg)
    | .call path args => call path args (← args.mapM visit)
    | .isNull arg _ => let _ ← visit arg; return 16
    | .binary op a b =>
      need ([BinOp.and,.or,.eq,.ne].contains op)
      let left ← visit a
      if op == .and || op == .or then need (left == 16)
      let right ← visit b
      if op == .and || op == .or then need (right == 16)
      else need ([23,26].contains left && [23,26].contains right)
      return 16
    | .caseExpr none [(test,yes)] no =>
      need ((← visit test) == 16)
      let branch ← visit yes
      if let some other := no then need ((← visit other) == branch)
      return branch
    | _ => outside

private def columnType (n : Nat) := if n == 705 then 25 else n

private def analyze : Nat → Advanced.Query → Check Fields
  | 0,_ => outside
  | fuel+1,q => do
    let ⟨body,ctes,false,[],none,none,[],false⟩ := q | outside
    need ((ctes.map (·.name)).eraseDups.length == ctes.length)
    for c in ctes do
      need (TableNamespace.idOK c.name && c.options == {} && c.columns.all TableNamespace.idOK)
      let fields ← analyze fuel c.query
      need (c.columns.length ≤ fields.length)
    match body with
    | .select ⟨items,none,predicate,[],none,false,[]⟩ =>
      need (!items.isEmpty && items.length ≤ 1664)
      let fields ← items.mapM fun item => do
        let .expression e alias := item | outside
        need (alias.all TableNamespace.idOK)
        return (outputName e alias, columnType (← expression 64 e))
      if let some test := predicate then need ((← expression 64 test) == 16)
      return fields
    | .values rows =>
      let first :: _ := rows | outside
      need (!first.isEmpty && first.length ≤ 1664 && rows.all (·.length == first.length))
      let types ← rows.mapM (fun row => row.mapM (expression 64))
      let head :: rest := types | outside
      need (rest.all (· == head))
      return head.zipIdx.map fun (ty,i) => ("column" ++ toString (i+1),columnType ty)
    | _ => outside

def evaluate (q : Advanced.Query) : Option (Except String (List (String × Nat))) :=
  match analyze 16 q with
  | .ok fields => some (.ok fields)
  | .error (some state) => some (.error state)
  | .error none => none

end SQLean.InitialCatalog.RegistryInputs
