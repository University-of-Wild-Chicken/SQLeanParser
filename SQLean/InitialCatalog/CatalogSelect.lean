import SQLean.AdvancedQueryValidation
import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.FunctionInventory
import SQLean.SelectContract.StockOperators
import SQLean.SelectContract.PgScalarSignatures

/-! Projections over the complete stock catalog descriptors.

A binding is identified by its range variable and field, not its result
label. JOIN predicates see the two inputs before null extension. Aggregate
arguments, sort keys and filters belong to the same query level. Grouped
targets may retain grouping keys and fields functionally dependent
on a declared primary key. Subqueries and table functions carry their
outer references back to the grouping check. -/
namespace SQLean.InitialCatalog.CatalogSelect
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-catalog-select-v0.1"

def conditions := ["The PostgreSQL 16.15 catalog descriptors and built-in signatures match the stock UTF8 cluster. The bootstrap user can read the referenced catalog objects. Values, privileges during execution and runtime function behavior remain external."]

private def catalog : List SystemRelations.Descriptor :=
  (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ SystemRelations.descriptors

private def oid := ScalarType.catalogAtom .oid
private def charType := ScalarType.catalogAtom .internalChar
private def oidVector := ScalarType.catalogAtom .oidvector
private def oidIds : List CatalogAtom := [.oid,.regtype,.regclass,.regnamespace,.regproc,
  .regprocedure,.regrole,.regoper,.regoperator,.regcollation,.regconfig,.regdictionary]

private def oidLike : ScalarType → Bool
  | .catalogAtom a => oidIds.contains a
  | _ => false

private def integral (t : ScalarType) := [.smallInt,.int32,.int64].contains t
private def textual (t : ScalarType) := t == .name || t == .text
private def comparable (t : ScalarType) :=
  oidLike t || integral t || textual t || t == charType ||
    [ScalarType.bool,.real,.doublePrecision,oidVector].contains t

private abbrev Key := Name × Name
private abbrev Sources := List (Name × List OutputColumn)

private def distinct (rs : Sources) := (rs.map Prod.fst).eraseDups.length == rs.length

private structure Value where
  base : ScalarType
  nullable : Bool := true
  coll : Option CollationId := base.defaultCollation
  free : List Key := []
  direct : List Key := []
  aggregate : Bool := false
  child : Bool := false
  /-- An untyped literal, prior to contextual conversion. -/
  unknown : Bool := false

private def collect (t : ScalarType) (args : List Value) : Value :=
  let coll := if (t == .text || t == .array .text) && args.any (·.coll == some .c) then
      some CollationId.c
    else t.defaultCollation
  {base := t, coll, free := args.flatMap (·.free), aggregate := args.any (·.aggregate),
    child := args.any (·.child), direct := args.flatMap (·.direct)}

/-- A gap is different from PostgreSQL rejecting the input. Bind in this
monad to stop on the first failure of either kind. In particular an
unproved argument cannot be skipped to assert a later catalog error. -/
private abbrev Check := Except (Option String)
private def outside : Check α := .error none
private def reject (state : String) : Check α := .error (some state)
private def need (ok : Bool) : Check Unit := unless ok do throw none
private def requireSome : Option α → Check α
  | none => outside
  | some x => .ok x

private def heapFields : List OutputColumn :=
  [⟨"tableoid",⟨oid,false⟩,none⟩, ⟨"xmin",⟨.catalogAtom .xid,false⟩,none⟩,
   ⟨"xmax",⟨.catalogAtom .xid,false⟩,none⟩,⟨"ctid",⟨.catalogAtom .tid,false⟩,none⟩]

private def bind (localRows outer : Sources) (q : Option Name) (name : Name) : Check Value := do
  need (TableNamespace.idOK name && q.all TableNamespace.idOK && !["cmin","cmax"].contains name)
  let matchesIn := fun (rows : Sources) => rows.flatMap (fun (k,cs) =>
    if q.all (· == k) then (cs.filter (·.name == name)).map (k,·) else [])
  let here := matchesIn localRows
  let candidates := if here.isEmpty then matchesIn outer else here
  match candidates with
  | [(rel,c)] =>
    return {base := c.type.base, nullable := c.type.nullable, coll := c.collation, free := [(rel,name)], direct := [(rel,name)]}
  | [] =>
    if let some qualifier := q then
      unless (localRows ++ outer).any (·.1 == qualifier) do return ← reject "42P01"
      -- Unary functional notation on a record is a second lookup route.
      need (!routineNames.contains name && !catalogNames.contains name)
    else need (!(localRows ++ outer).any (·.1 == name))
    reject "42703"
  | _ =>
    -- When nested sources have been combined into an outer scope we
    -- cannot tell whether equal names were in the very same query level.
    need (!here.isEmpty)
    reject "42702"

private def comparablePair (x y : Value) : Bool :=
  (x.base == y.base && (comparable x.base || [.array .text,.array .name,.array oid,.array charType,.catalogAtom .xid].contains x.base)) ||
  ((oidLike x.base || integral x.base) && (oidLike y.base || integral y.base)) ||
  (textual x.base && textual y.base) ||
  (x.base == .real && integral y.base) ||
  (x.base == charType && y.unknown) || (x.unknown && y.base == charType)

private def ident (s : String) :=
  TableNamespace.idOK s && s.toList.head?.any (fun c => c.isLower || c == '_') &&
    s.toList.all (fun c => c.isLower || c.isDigit || c == '_')

private def decimal (s : String) :=
  !s.isEmpty && s.length ≤ 9 && s.toList.all Char.isDigit && (s == "0" || !s.startsWith "0")

private def argumentOid : String → Option Nat
  | "int" | "int4" | "integer" => some 23
  | "boolean" | "bool" => some 16
  | "text" => some 25
  | "text[]" => some 1009
  | "json" => some 114
  | "jsonb" => some 3802
  | "cstring" => some 2275
  | "void" => some 2278
  | "double precision" | "float8" => some 701
  | _ => none

private def signature (extended : Bool) (s : String) : Option (String × List Nat) := do
  guard (s.endsWith ")")
  let [fn,raw] := (s.dropEnd 1).toString.splitOn "(" | none
  let args := if raw.isEmpty then [] else raw.splitOn ","
  let types ← args.mapM (fun a =>
    let t := a.trimAscii.toString
    if extended && t == "oid" then some 26
    else if extended && t == "float4" then some 700
    else if extended && t == "\"char\"" then some 18
    else argumentOid t)
  return (fn,types)

/-- Simple registry input spellings, without quoted components or search
path dependencies. A pg_temp name is only absent in the initial session. -/
private def registry (extended : Bool) (k : CatalogAtom) (s : String) : Check Unit := do
  if k == .regcollation && ["\"default\"","\"C\"","\"POSIX\""].contains s then return ()
  if (k == .regclass || k == .regnamespace) && decimal s then return ()
  if k == .regtype && ["information_schema.yes_or_no","\"any\""].contains s then return ()
  if k == .regtype && ["int","smallint","integer","bigint","boolean","int[]","integer[]","smallint[]","bigint[]","boolean[]"].contains s then return ()
  if k == .regrole && ident s then
    if roleNames.contains s then return ()
    return ← reject "42704"
  if k == .regoperator then
    let (op,types) ← requireSome (signature extended s)
    need ((["=","<>"].contains op && [[16,16],[23,23],[25,25]].contains types) ||
      (["+", "pg_catalog.+"].contains op && types == [701,701]) ||
      (extended && ["=","pg_catalog.="].contains op && types == [18,18]) ||
      (extended && ["+","-","pg_catalog.+","pg_catalog.-"].contains op &&
        (types == [700,700] || types == [701,701])))
    return ()
  -- regprocedure input resolves all argument type identities first.
  -- The inventory records positive signatures, not a complete list of
  -- overloads. Only a missing name or an empty namespace proves absence.
  if extended && k == .regprocedure then
    if let some (fn,args) := signature true s then
      match fn.splitOn "." with
      | ["public",name] =>
        need (ident name)
        return ← reject "42883"
      | [name] | ["pg_catalog",name] =>
        need (ident name)
        if !routineNames.contains name then return ← reject "42883"
        if FunctionInventory.signatures.any (fun f => f.name == name && f.inputs == args) then
          return ()
      | _ => return ← outside
  if extended && k == .regcollation && ["pg_catalog.\"C\"","pg_catalog.\"POSIX\"","pg_catalog.\"default\""].contains s then
    return ()
  -- regclassin also accepts a single unquoted name with punctuation.
  -- Exclude quoting, whitespace, qualification and numeric OID input.
  if extended && k == .regclass && TableNamespace.idOK s &&
      s.toList.any (fun c => "%$@#".toList.contains c) &&
      s.toList.all (fun c => c.isLower || c.isDigit || "_%$@#".toList.contains c) then
    if !relationNames.contains s then return ← reject "42P01"
    return ()
  let n ← match s.splitOn "." with
    | [v] | ["pg_catalog",v] => pure v
    | [ns,v] =>
      need (ident ns && ident v && (ns == "pg_temp" || ns == "public" || unknownSchema ns))
      if k == .regclass then reject "42P01"
      else if extended && unknownSchema ns && k == .regtype &&
          (PostgresGrammar.Generated.keyword v).isNone then reject "3F000"
      else if extended && ns == "public" && k == .regtype &&
          ((PostgresGrammar.Generated.keyword v).isNone || v == "xml") then reject "42704"
      else if k == .regconfig || k == .regdictionary then reject "42704"
      else outside
    | _ => outside
  if k == .regproc then
    need (["array_subscript_handler","dispell_init","btequalimage"].contains n ||
      (extended && n == "heap_tableam_handler" && routineNames.contains n))
    return ()
  if k == .regprocedure then
    -- regprocedurein resolves the argument type list before searching
    -- for an overload with that signature.
    if n.endsWith ")" then
      if let [fn,arg] := (n.dropEnd 1).toString.splitOn "(" then
        let t := arg.trimAscii.toString
        if ident fn && ident t && (PostgresGrammar.Generated.keyword t).isNone &&
            (argumentOid t).isNone then
          if let some (.noType _) := QueryLookup.expression 3 (.cast .null ⟨.named none t,[]⟩) then
            return ← reject "42704"
    let (fn,types) ← requireSome (signature extended n)
    need (match fn,types with
      | "shell_in",[2275] | "shell_out",[2278] => true
      | "count",[] | "row_number",[] | "version",[] | "rank",[] | "dense_rank",[] | "jsonb_extract_path",[3802,1009]
      | "json_extract_path",[114,1009] | "make_interval",[23,23,23,23,23,23,701] => true
      | _,_ => false)
    return ()
  if k == .regtype then
    if n.endsWith "[]" then
      let elem := (n.dropEnd 2).toString
      need (ident elem && ((PostgresGrammar.Generated.keyword elem).isNone || elem == "anyarray"))
      if elem == "anyarray" || !catalogNames.contains elem then return ← reject "42704"
      need (["text","int4","bool","int8","name","float8","oid"].contains elem)
      return ()
    need (ident n && ((PostgresGrammar.Generated.keyword n).isNone ||
      (extended && ["json","jsonb"].contains n) ||
      ["interval","xml","bool","text","varchar","name","numeric","int4","int8","int2","oid"].contains n))
    if !catalogNames.contains n then return ← reject "42704"
    return ()
  need (k == .regclass && ident n)
  if !relationNames.contains n then reject "42P01"

private def lsn (s : String) : Check Unit := do
  let [a,b] := s.splitOn "/" | outside
  need (!a.isEmpty && !b.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '/'))
  let good := fun (d : String) => d.length ≤ 8 && d.toLower.toList.all fun c =>
    c.isDigit || ('a' ≤ c && c ≤ 'f')
  if !good a || !good b then reject "22P02"

private def cast (extended : Bool) (arg : Advanced.Expr) (x : Value) (t : Advanced.DataType) : Check Value := do
  let ty := x.base
  let val := fun target => {collect target [x] with nullable := x.nullable}
  if arg == .null && t.modifiers.isEmpty then
    if let some target := expressionScalarType t then
      if target.numericRank.isSome || target.isString ||
          [charType, .bytea, .bool, .date, .time [], .timeTZ [], .timestamp [],
           .timestampTZ [], .interval [], .json, .jsonb, .uuid].contains target then
        return {base := target}
  match t with
  | ⟨.named ns n,[]⟩ =>
    need (ns.all (· == "pg_catalog"))
    if n == "oid" && (arg == .null || integral ty) then return val oid
    if n == "int2" && integral ty then return val .smallInt
    if extended && n == "float8" && ty == .real then return val .doublePrecision
    if extended && n == "bool" && ty == .text && !x.unknown then return val .bool
    if n == "oidvector" then
      if ty == .text && !x.unknown then return val oidVector
      let .literal (.text s) := arg | outside
      need ((s.splitOn " ").all decimal)
      return val oidVector
    if n == "anyarray" && ty == .int32 then return ← reject "42846"
    if n == "char" && ty == .text then return val charType
    let k ← requireSome (oidIds.find? (·.name == n))
    let target := ScalarType.catalogAtom k
    if let .literal (.text s) := arg then
      if k == .regnamespace && ident s then
        if s == "pg_temp" then return ← reject "3F000"
        need (schemas.contains s || unknownSchema s)
        if unknownSchema s then return ← reject "3F000"
      else registry extended k s
      return val target
    if extended && k == .regprocedure && ((ty == .text && !x.unknown) || ty == .catalogAtom .regproc) then
      return val target
    if (ty == .catalogAtom .regtype && k == .regclass) ||
        (ty == .catalogAtom .regclass && k == .regtype) then return ← reject "42846"
    need (ty == oid || ty == target || (k == .regtype && ty == .text && !x.unknown) || (k == .oid && oidLike ty) ||
      (k == .oid && textual ty && !x.unknown) || (k == .regclass && integral ty) ||
      (k == .regrole && arg == .contextValue .currentUser) ||
      (k == .regnamespace && ty == .name && (arg == .contextValue .currentSchema ||
        arg == .call ["current_schema"] [])))
    return val target
  | ⟨.text,[]⟩ =>
    need (comparable ty || ty == .catalogAtom .nodeTree || ty == .catalogAtom .int2vector ||
      (extended && [ScalarType.catalogAtom .xid,.catalogAtom .xid8].contains ty) ||
      [ScalarType.array .text,.array oid,.array .name,.array charType,.array (.catalogAtom .aclitem)].contains ty)
    return {val .text with coll := some (x.coll.getD .databaseDefault)}
  | ⟨.smallInt,[]⟩ => need (integral ty); return val .smallInt
  | ⟨.bigInt,[]⟩ | ⟨.int,[]⟩ =>
    if let .literal (.text s) := arg then
      let dest := if t.name == .bigInt then ScalarType.int64 else .int32
      match LiteralInput.classify dest s with
      | .refused code => return ← reject code
      | .accepted => return val dest
      | _ => outside
    need (ty == oid || integral ty || ty == .real || (ty == .text && !x.unknown))
    return val (if t.name == .bigInt then .int64 else .int32)
  | ⟨.array .text,[]⟩ =>
    need (ty == .array (.catalogAtom .aclitem) || ty == .array .name || ty == .array .text ||
      (extended && (arg == .literal (.text "{}") || ty == .array charType)))
    return val (.array .text)
  | ⟨.array .int,[]⟩ =>
    need (ty == .array .int32 || (extended && ty == .array oid))
    return val (.array .int32)
  | ⟨.array (.named ns "aclitem"),[]⟩ =>
    need (extended && ns.all (· == "pg_catalog") && arg == .null)
    return val (.array (.catalogAtom .aclitem))
  | ⟨.array (.named ns "regtype"),[]⟩ =>
    need (ns.all (· == "pg_catalog") && ty == oidVector)
    return val (.array (.catalogAtom .regtype))
  | ⟨.array .smallInt,[]⟩ =>
    need (ty == .catalogAtom .int2vector)
    return val (.array .smallInt)
  | ⟨.array (.named ns "regnamespace"),[]⟩ =>
    need (ns.all (· == "pg_catalog") && ty == .array .name)
    return val (.array (.catalogAtom .regnamespace))
  | ⟨.name,[]⟩ => need (textual ty); return val .name
  | ⟨.array .name,[]⟩ =>
    if extended && ty == .array .text then return val (.array .name)
    let .literal (.text raw) := arg | outside
    need (raw.startsWith "{" && raw.endsWith "}" &&
      (((raw.drop 1).dropEnd 1).toString.splitOn ",").all ident)
    return val (.array .name)
  | ⟨.bool,[]⟩ =>
    need (ty == .text && !x.unknown)
    return val .bool
  | ⟨.array .bigInt,[]⟩ =>
    need (ty == .array oid)
    return val (.array .int64)
  | ⟨.array (.named ns "oid"),[]⟩ =>
    if extended && ns.all (· == "pg_catalog") then
      if let .literal (.text input) := arg then
        if input.startsWith "{" && input.endsWith "}" &&
            (((input.drop 1).dropEnd 1).toString.splitOn ",").all decimal then return val (.array oid)
    need (ns.all (· == "pg_catalog") &&
      (arg == .literal (.text "{}") || ty == oidVector || ty == .array (.catalogAtom .regtype) || ty == .array oid))
    return val (.array oid)
  | ⟨.json,[]⟩ | ⟨.jsonb,[]⟩ =>
    if let .literal (.text raw) := arg then
      need (["[]","{}","null"].contains raw)
    else need (ty == .json || ty == .jsonb)
    return val (if t.name == .jsonb then .jsonb else .json)
  | _ => outside

private def privilege (n : Name) :=
  ["pg_has_role","has_schema_privilege","has_language_privilege","has_type_privilege",
    "has_database_privilege","has_tablespace_privilege","has_table_privilege",
    "has_function_privilege","has_sequence_privilege","has_foreign_data_wrapper_privilege"].contains n

/-- PostgreSQL's two catalog vector types accept anyarray arguments.
The actual element identities drive both unnest and quantified comparisons. -/
inductive ArrayElement : ScalarType → ScalarType → Prop where
  | sql : ArrayElement (.array t) t
  | oidVector : ArrayElement (.catalogAtom .oidvector) (.catalogAtom .oid)
  | intVector : ArrayElement (.catalogAtom .int2vector) .smallInt

theorem ArrayElement.unique {t a b : ScalarType} (ha : ArrayElement t a) (hb : ArrayElement t b) :
    a = b := by
  cases ha <;> cases hb <;> rfl

private def element? : (t : ScalarType) → Option {e // ArrayElement t e}
  | .array t => some ⟨t,.sql⟩
  | .catalogAtom .oidvector => some ⟨oid,.oidVector⟩
  | .catalogAtom .int2vector => some ⟨.smallInt,.intVector⟩
  | _ => none

private def arrayBase (t : ScalarType) := (element? t).map Subtype.val

/-- Exact input OIDs for stock metadata queries. No overload selection by
name alone and no implicit application of defaults, polymorphism or SRFs. -/
private def metadataCall (name : Name) (args : List ScalarType) : Option ScalarType := do
  let inputs ← args.mapM fun t => match t with
    | .catalogAtom .oid => some 26
    | .bool => some 16
    | _ => none
  guard (["pg_get_ruledef","pg_get_function_sqlbody","pg_get_function_result",
    "pg_function_is_visible","pg_opclass_is_visible","pg_stat_get_tuples_hot_updated",
    "pg_current_xact_id"].contains name)
  let signature ← FunctionInventory.signatures.find? (fun f => f.name == name && f.inputs == inputs)
  guard (!signature.returnsSet && signature.outputs.isEmpty)
  FunctionInventory.scalar signature.result

private def scalarCall (extended : Bool) (n : Name) (ts : List ScalarType) : Option ScalarType := do
  if extended then
    if let some t := metadataCall n ts then return t
    if n == "pg_get_viewdef" && ts == [oid,.bool] then return .text
    if n == "pg_get_expr" && ts == [.catalogAtom .nodeTree,oid,.bool] then return .text
    if n == "starts_with" && ts == [.name,.text] then return .bool
    if n == "octet_length" && ts == [.bytea] then return .int32
    if n == "get_byte" && ts == [.bytea,.int32] then return .int32
    if ts.isEmpty && ["json_build_array","json_build_object"].contains n then return .json
    if ts.isEmpty && ["jsonb_build_array","jsonb_build_object"].contains n then return .jsonb
  if ["json_build_object","jsonb_build_object","json_build_array","jsonb_build_array"].contains n then
    guard (!ts.isEmpty && ts.length ≤ 100 &&
      (n.endsWith "array" || ts.length % 2 == 0) &&
      !ts.any (fun t => [.catalogAtom .nodeTree,.catalogAtom .anyarray].contains t))
    return if n.startsWith "jsonb" then .jsonb else .json
  if privilege n then
    let users := [oid,.name]
    guard ((ts.length == 2 || (ts.length == 3 && ts.head?.any users.contains)) &&
      ts.reverse.head? == some .text &&
      ts.reverse[1]?.any fun t => [oid,.name,.text].contains t)
    return .bool
  match n,ts with
  -- A bound pg_stats histogram is anyarray, not an untyped literal.
  -- to_jsonb takes one anyelement and returns a concrete jsonb.
  | "to_jsonb",[.catalogAtom .anyarray] => return .jsonb
  | "pg_encoding_to_char",[.int32] => return .name
  | "pg_char_to_encoding",[.name] | "pg_char_to_encoding",[.text] => return .int32
  | "current_schemas",[.bool] => return .array .name
  | "current_setting",[.text] | "current_setting",[.text,.bool] => return .text
  | "current_database",[] | "current_schema",[] => return .name
  | "pg_my_temp_schema",[] | "pg_event_trigger_table_rewrite_oid",[] => return oid
  | "quote_ident",[x] => guard (textual x); return .text
  | "replace",[.text,.text,.text] => return .text
  | "pg_typeof",[_] => return .catalogAtom .regtype
  | "array_length",[t,.int32] | "array_upper",[t,.int32] | "array_lower",[t,.int32] =>
    guard (element? t).isSome
    return .int32
  | "array_ndims",[t] | "cardinality",[t] =>
    guard (element? t).isSome
    return .int32
  | "array_dims",[t] =>
    guard (element? t).isSome
    return .text
  | "to_regnamespace",[.text] => return .catalogAtom .regnamespace
  | "to_regprocedure",[.text] => return .catalogAtom .regprocedure
  | "to_regclass",[.text] => return .catalogAtom .regclass
  | "to_regtype",[.text] => return .catalogAtom .regtype
  | "pg_backend_pid",[] => return .int32
  | "pg_terminate_backend",[.int32,t] => guard (integral t); return .bool
  | "pg_collation_is_visible",[.catalogAtom .oid] | "row_security_active",[.catalogAtom .oid] =>
    return .bool
  | "has_column_privilege",[.catalogAtom .oid,t,.text] =>
    guard (t == .smallInt || textual t); return .bool
  | "pg_get_statisticsobjdef_expressions",[.catalogAtom .oid] => return .array .text
  | "pg_replication_origin_progress",[x,.bool] =>
    guard (textual x); return .catalogAtom .pgLsn
  | "regexp_replace",[.text,.text,.text] | "regexp_replace",[.text,.text,.text,.text] => return .text
  | "substr",[.text,.int32] | "substr",[.text,.int32,.int32] => return .text
  | "strpos",[.text,.text] => return .int32
  | "has_parameter_privilege",[.catalogAtom .oid,.text,.text] => return .bool
  | "pg_get_userbyid",[.catalogAtom .oid] => return .name
  | "pg_table_is_visible",[.catalogAtom .oid] | "pg_type_is_visible",[.catalogAtom .oid]
  | "pg_index_has_property",[.catalogAtom .oid,.text] => return .bool
  | "pg_database_collation_actual_version",[.catalogAtom .oid]
  | "pg_tablespace_location",[.catalogAtom .oid]
  | "pg_collation_actual_version",[.catalogAtom .oid]
  | "format_type",[.catalogAtom .oid,.int32]
  | "oidvectortypes",[.catalogAtom .oidvector]
  | "array_to_string",[.array _,.text]
  | "pg_get_expr",[.catalogAtom .nodeTree,.catalogAtom .oid]
  | "pg_get_expr",[.catalogAtom .nodeTree,.int32]
  | "encode",[.bytea,.text] => return .text
  | "left",[x,.int32] | "upper",[x] | "lower",[x] => guard (textual x); return .text
  | "split_part",[x,.text,.int32] => guard (textual x); return .text
  | _,_ => none

private def aggName (n : Name) :=
  ["max","min","json_agg","jsonb_agg","json_object_agg","jsonb_object_agg","bool_and","bool_or","array_agg","string_agg"].contains n

/-- Resolve the signature before transforming aggregate ORDER BY keys.
This prevents a missing sort field from masking an earlier overload error. -/
private def aggregateType (name : Name) (args : List Value) : Option ScalarType := do
  let args := match name,args with
    | "string_agg",[a,b] => [a,{b with unknown := false}]
    | _,_ => args
  guard (args.all (fun a => !a.unknown && ![.catalogAtom .nodeTree,.catalogAtom .anyarray].contains a.base))
  let types : List ScalarType := args.map (·.base)
  match name,types with
  | "json_agg",[_] | "json_object_agg",[_,_] => some ScalarType.json
  | "jsonb_agg",[_] | "jsonb_object_agg",[_,_] => some .jsonb
  | "max",[.catalogAtom .oid] | "min",[.catalogAtom .oid] => some oid
  | "bool_and",[.bool] | "bool_or",[.bool] => some .bool
  | "string_agg",[.name,.text] | "string_agg",[.text,.text] => some .text
  | "array_agg",[t] => do
    guard (comparable t && t != oidVector)
    some (.array t)
  | _,_ => none

/-- Routine lookup and concrete result selection precede transformation
of the sort list. Unknown input cannot specialize anyelement. -/
private def signatureCheck (n : Name) (args : List Value) : Check Unit := do
  if let [x] := args then
    if n == "array_agg" && x.base == .catalogAtom .nodeTree then reject "42704"
    if ["bool_and","bool_or"].contains n && !x.unknown && (textual x.base || integral x.base) then
      reject "42883"
    if ["json_agg","jsonb_agg"].contains n && x.unknown then reject "42804"
    if ["lower","upper"].contains n && textual x.base then reject "42809"
  need ((aggregateType n args).isSome)

private def boolean (x : Value) : Check Unit := do
  need (!x.unknown)
  if x.base != .bool then reject "42804"

private def aggregate (rs : Sources) (name : Name) (args order : List Value) : Option Value := do
  let result ← aggregateType name args
  let terms := args ++ order
  -- Direct local variables fix the aggregate level. Preserve references
  -- to older levels for their own grouping checks.
  let here := fun (k : Key) => rs.any (·.1 == k.1)
  guard (terms.all (!·.aggregate) &&
    terms.any (fun a => a.direct.any here) && order.all (fun a => !a.unknown && comparable a.base))
  return {base := result, aggregate := true, free := (terms.flatMap (·.free)).filter (!here ·),
          coll := if result.isArray then (args.head?.bind (·.coll)) else none}

private def coalesce (args : List Advanced.Expr) (a b : Value) : Option Value := do
  if b.unknown then
    match (args[1]? : Option Advanced.Expr) with
    | some (.literal (.text v)) =>
      guard (([ScalarType.json,.jsonb].contains a.base && ["[]","{}"].contains v) ||
        (a.base.isArray && v == "{}") || textual a.base)
    | some .null => pure ()
    | _ => none
  else guard (a.base == b.base || (a.base == .numeric [] && integral b.base))
  return {collect a.base [a,b] with nullable := a.nullable && b.nullable}

private structure Projection where
  columns : List OutputColumn
  remote : List Key

private def casetype (subject : Option Value) (branches : List (Value × Value))
    (otherwise : Option Value) : Option Value := do
  guard (!branches.isEmpty)
  let choices := branches.map Prod.snd ++ otherwise.toList
  let test := branches.map Prod.fst
  match subject with
  | none => guard (test.all (·.base == .bool))
  | some a => guard (test.all (comparablePair a))
  -- CASE considers ELSE first. regtype is binary coercible to oid.
  if otherwise.any (·.base == oid) && choices.all (fun c => c.base == oid || c.base == .catalogAtom .regtype) then
    return collect oid (subject.toList ++ choices ++ test)
  let x := (choices.find? (!·.unknown)).getD {base := .text}
  guard (choices.all fun c =>
    if c.unknown then textual x.base || c.nullable else c.base == x.base &&
      (c.coll == x.coll || (x.base == .array .text &&
        [some CollationId.c,some .databaseDefault].contains c.coll &&
        [some CollationId.c,some .databaseDefault].contains x.coll)))
  let coll := if choices.any (·.coll == some .c) then some CollationId.c else x.coll
  return {collect x.base (subject.toList ++ choices ++ test) with coll}

private def sameType (xs : List Value) : Option ScalarType := do
  let first :: rest := xs | none
  guard (rest.all (fun x => x.base == first.base && x.coll == first.coll))
  return first.base

/-- Unqualified operands resolve columns before table aliases. A unique
local alias is itself a legal whole-row input when no visible column
matches it. This grants no scalar type or overload to the composite. -/
private def operand (rs outer : Sources) (visit : Advanced.Expr → Check Value)
    (e : Advanced.Expr) : Check Unit := do
  if let .column none n none := e then
    if TableNamespace.idOK n && !["cmin","cmax"].contains n &&
        !(rs ++ outer).any (fun r => r.2.any (·.name == n)) &&
        (rs.filter (·.1 == n)).length == 1 then return ()
  let _ ← visit e
  return ()

/-- PostgreSQL transforms the left and right arguments before looking
up an operator. A present symbol without a proved overload stays open. -/
private def operatorResult (present : Bool) (left right : Check Unit) : Check Value :=
  match left with
  | .error failure => .error failure
  | .ok () => match right with
    | .error failure => .error failure
    | .ok () => if present then outside else reject "42883"

private theorem operator_bound_first (present : Bool) (failure : Option String) :
    operatorResult present (.ok ()) (.error failure) = .error failure := by rfl

private theorem missing_operator_requires_bound {a b : Check Unit}
    (ha : a ≠ reject "42883") (hb : b ≠ reject "42883")
    (h : operatorResult present a b = reject "42883") :
    a = .ok () ∧ b = .ok () ∧ present = false := by
  cases a with
  | error _ => exact False.elim (ha (by simpa [operatorResult, reject] using h))
  | ok a =>
    cases a
    cases b with
    | error _ => exact False.elim (hb (by simpa [operatorResult, reject] using h))
    | ok b =>
      cases b
      cases present
      · exact ⟨rfl,rfl,rfl⟩
      · simp [operatorResult, reject, outside] at h

/-- Preserve a bound catalog field's native identity until overload selection,
including pg_node_tree and the three extended statistics types. Only
collatable input targets can pass their collation on to a text result. -/
private def fixedScalar (path : List Name) (args : List Advanced.Expr) (ts : List Value) : Check Value := do
  let n ← requireSome (builtinName path)
  need (generatedCoercionFunctions.contains n || n == "to_date")
  let inputs := ts.map fun t => if t.unknown then ScalarInput.unknown t.nullable
                                else .known ⟨t.base,t.nullable⟩
  match fixedCallSelection path inputs (args.map functionStringLiteral) with
  | .error err => throw err.sqlstate
  | .ok selected =>
    let coerced := ts.zipWith (fun t target =>
      if target.collatable then t else { t with coll := none }) selected.inputs
    return { collect selected.result.base coerced with nullable := selected.result.nullable }

private def expr (extended : Bool) (rs outer : Sources) (sub : Advanced.Query → Check Projection) :
    Nat → Advanced.Expr → Check Value
  | 0,_ => outside
  | fuel+1,e => do
    let visit : Advanced.Expr → Check Value := expr extended rs outer sub fuel
    match e with
    | .literal (.int n) | .unary .neg (.literal (.int n)) =>
      need (n ≤ 2147483647)
      return {base := .int32, nullable := false}
    | .literal (.text _) => return {base := .text, nullable := false, unknown := true}
    | .literal (.bool _) => return {base := .bool, nullable := false}
    | .null => return {base := .text, unknown := true}
    | .column q n none => bind rs outer q n
    | .contextValue c =>
      need ([ContextValue.currentUser,.currentRole,.currentSchema,.currentCatalog,.sessionUser,.user].contains c)
      return {base := .name}
    | .cast (.array []) ⟨.array .bigInt,[]⟩ => return {base := .array .int64, nullable := false}
    | .cast (.array []) ⟨.array .text,[]⟩ => return {base := .array .text, nullable := false}
    | .cast (.call path [a]) ⟨.text,[]⟩ => do
      if builtinName path == some "boolout" then
        let x ← visit a
        need (x.base == .bool)
        return collect .text [x]
      cast extended (.call path [a]) (← visit (.call path [a])) ⟨.text,[]⟩
    | .cast a ty =>
      if let .named ns n := ty.name then
        need (ns.all (· == "pg_catalog") && catalogNames.contains n)
      cast extended a (← visit a) ty
    | .collate a path =>
      let x ← visit a
      if let [n] := path then
        if textual x.base && TableNamespace.idOK n && !collationNames.contains n then
          return ← reject "42704"
      need (textual x.base && (path == ["C"] || path == ["pg_catalog","C"]))
      return {x with coll := some .c, unknown := false}
    | .array xs =>
      let ts ← xs.mapM visit
      if ts.all (·.base == .catalogAtom .nodeTree) && !ts.isEmpty then return ← reject "42704"
      -- Catalog name fields carry C, while format_type and the text
      -- representation of an OID have implicit database-default collation.
      -- For this pair the non-default collation wins.
      if extended && !ts.isEmpty && ts.all (fun t => t.base == .text &&
          (t.coll == some .c || t.coll == some .databaseDefault)) then
        return collect (.array .text) ts
      if extended && !ts.isEmpty && ts.all (fun t => integral t.base) then
        let base := if ts.any (·.base == .int64) then ScalarType.int64
          else if ts.any (·.base == .int32) then .int32 else .smallInt
        return collect (.array base) ts
      if extended && ts.any (·.base == .name) && ts.all (fun t => t.unknown || t.base == .name) then
        return collect (.array .name) ts
      let t ← requireSome (sameType ts)
      need (comparable t && t != oidVector)
      return collect (.array t) ts
    | .greatest args =>
      let ts ← args.mapM visit
      need (ts.any (·.base == .int32) && ts.all (fun t => t.base == .smallInt || t.base == .int32))
      return collect .int32 ts
    | .pgScalar (.operatorCall op false) [a,b] =>
      need (extended && op.symbol.utf8ByteSize ≤ 63 &&
        (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]))
      let symbol := if op.symbol == "!=" then "<>" else op.symbol
      -- The integer bitwise overloads take like widths. Two integral
      -- arguments widen to the larger width, including a bound int2vector
      -- element compared with an int4 mask.
      if symbol == "&" then
        let x ← visit a
        let y ← visit b
        need (integral x.base && integral y.base)
        let width := if x.base == .int64 || y.base == .int64 then ScalarType.int64
          else if x.base == .int32 || y.base == .int32 then .int32 else .smallInt
        return collect width [x,y]
      operatorResult (stockOperatorNames.contains symbol)
        (operand rs outer visit a) (operand rs outer visit b)
    | .pgScalar .absolute [a] =>
      let x ← visit a
      if x.base == .text && !x.unknown then return ← reject "42883"
      outside
    | .coalesce [a,b] =>
      let x ← visit a
      let y ← visit b
      if extended && x.base == .int64 && y.base == .int32 then
        return {collect .int64 [x,y] with nullable := x.nullable && y.nullable}
      requireSome (coalesce [a,b] x y)
    | .coalesce args =>
      need (extended && !args.isEmpty)
      let ts ← args.mapM visit
      let t ← requireSome (sameType ts)
      need (oidLike t && ts.all (!·.unknown))
      return {collect t ts with nullable := ts.all (·.nullable)}
    | .nullIf a b =>
      let x ← visit a
      let y ← visit b
      if extended && x.base == .text && y.base == .text then return collect .text [x,y]
      need (x.base == oid && y.base == .int32)
      return collect oid [x,y]
    | .substring .from [a,b] =>
      let x ← visit a
      let y ← visit b
      need (x.base == .text && y.base == .text)
      return collect .text [x,y]
    | .caseExpr s pairs fallback =>
      let subject ← s.mapM visit
      let cases ← pairs.mapM fun (a,b) => do
        let cond ← visit a
        need (match subject with
          | none => cond.base == .bool
          | some x => comparablePair x cond)
        pure (cond,← visit b)
      requireSome (casetype subject cases (← fallback.mapM visit))
    | .isNull arg _ => return {collect .bool [← visit arg] with nullable := false}
    | .unary .not a =>
      let x ← visit a
      need (x.base == .bool)
      return x
    | .distinctFrom a b _ =>
      let x ← visit a
      let y ← visit b
      need (comparablePair x y)
      return {collect .bool [x,y] with nullable := false}
    | .between a lo hi _ =>
      -- Both comparisons exist on the OID domain, with nonnegative
      -- int4 literal endpoints. No data or selectivity is inferred.
      need (extended && (lo matches .literal (.int _)) && (hi matches .literal (.int _)))
      let x ← visit a
      need (x.base == oid)
      let l ← visit lo
      let h ← visit hi
      return collect .bool [x,l,h]
    | .binary op (.row xs) (.row ys) =>
      need (op == .eq && xs.length == ys.length && !xs.isEmpty)
      let left ← xs.mapM visit
      let right ← ys.mapM visit
      need ((left.zip right).all fun (x,y) => comparablePair x y)
      return collect .bool (left ++ right)
    | .binary op a b =>
      let x ← visit a
      if op == .and || op == .or then boolean x
      let y ← visit b
      if (op == .add || op == .sub) && integral x.base && integral y.base then
        let ty := if x.base == .int64 || y.base == .int64 then ScalarType.int64
          else if x.base == .int32 || y.base == .int32 then .int32 else .smallInt
        return collect ty [x,y]
      if x.base == .catalogAtom .xid then
        if x.base == y.base && [.lt,.le,.gt,.ge].contains op then return ← reject "42883"
        need (op == .eq || op == .ne)
      if op == .eq && x.base == .catalogAtom .anyarray && y.base == oid then return ← reject "42883"
      if op == .add && x.base == .catalogAtom .pgMcvList && y.base == .int32 then return ← reject "42883"
      if x.base == .catalogAtom .pgLsn && [.eq,.ne,.lt,.le,.gt,.ge].contains op then
        let .literal (.text raw) := b | outside
        lsn raw
        return collect .bool [x,y]
      if extended && op == .eq && x.base == charType && y.base == .text && !y.unknown then
        return collect .bool [x,y]
      if op == .or || op == .and then boolean y
      else need ([.eq,.ne,.lt,.le,.gt,.ge].contains op && comparablePair x y)
      return collect .bool [x,y]
    | .pattern a (.literal (.text _)) _ | .regex a (.literal (.text _)) _ _ =>
      let x ← visit a
      need (textual x.base)
      return collect .bool [x]
    | .concat a b =>
      let x ← visit a
      let y ← visit b
      if x.base == .jsonb && y.base == .jsonb then return collect .jsonb [x,y]
      if x.base == .catalogAtom .nodeTree && y.unknown then return ← reject "42725"
      if x.base == charType && y.base == .text && !y.unknown then return ← reject "42725"
      if x.base == oidVector && y.base == .text && !y.unknown then return ← reject "42883"
      if x.base == .catalogAtom .int2vector then
        let .literal (.text raw) := b | outside
        need (ident raw)
        return ← reject "22P02"
      need (textual x.base && (textual y.base || (x.base == .text && !x.unknown && oidLike y.base)))
      return collect .text [x,y]
    | .inList (.row fields) rows =>
      need (!fields.isEmpty && !rows.isEmpty)
      let left ← fields.mapM visit
      let right ← rows.mapM fun r => do
        let .row ys := r | outside
        let rhs ← ys.mapM visit
        need (left.length == rhs.length && (left.zip rhs).all fun (x,y) => comparablePair x y)
        return rhs
      return collect .bool (left ++ right.flatten)
    | .subscript a [.slice (some lo) (some hi)] =>
      need extended
      let x ← visit a
      let i ← visit lo
      let j ← visit hi
      need (x.base.isArray && i.base == .int32 && j.base == .int32)
      return collect x.base [x,i,j]
    | .subscript a [.index index] =>
      let x ← visit a
      let i ← visit index
      need (i.base == .smallInt || i.base == .int32)
      let t ← match x.base with
        | .array t => pure t
        | .catalogAtom .oidvector => pure oid
        | .catalogAtom .int2vector => pure .smallInt
        | _ => outside
      return collect t [x,i]
    | .inQuery a q =>
      let x ← visit a
      let child ← sub q
      let [c] := child.columns | outside
      let y : Value := {base := c.type.base, coll := c.collation, free := child.remote, child := true}
      need (comparablePair x y)
      return collect .bool [x,y]
    | .inList a args =>
      let x ← visit a
      let xs ← args.mapM visit
      need (!xs.isEmpty && xs.all (comparablePair x) &&
        ((sameType xs).isSome || (xs.all fun el => integral el.base || el.base == oid) ||
          (x.base == oid && xs.all fun el => el.base == .int32 || el.base == .catalogAtom .regcollation) ||
          (extended && x.base == .name && xs.all fun el => el.base == .name || el.unknown) ||
          (extended && x.base == oid && xs.all fun el => el.base == oid || el.base == .catalogAtom .regnamespace)))
      return collect .bool (x :: xs)
    | .quantifiedComparison .eq _ a b =>
      let x ← visit a
      let y ← visit b
      let element ← requireSome (arrayBase y.base)
      need ((x.base == .name && element == .name) ||
        (x.base == oid && element == .catalogAtom .regnamespace) ||
        (oidLike x.base && element == oid) ||
        (x.unknown && element == charType) ||
        (extended && x.unknown && element == .text) ||
        (x.base == .smallInt && element == .smallInt))
      return collect .bool [x,y]
    | .pgScalar (.quantifiedCall .variadic path labels []) args =>
      need (labels.length == args.length && labels.all Option.isNone && path.all TableNamespace.idOK)
      fixedScalar path args (← args.mapM visit)
    | .call path args =>
      if let [.column none field none] := args then
        if (builtinName path).any (fun n => ["to_jsonb","row_to_json","json_agg","jsonb_agg"].contains n) &&
            !rs.any (fun r => r.2.any (·.name == field)) then
          let [(_,fields)] := rs.filter (·.1 == field) | outside
          let keys := fields.map (fun c => (field,c.name))
          need (!keys.isEmpty)
          if let some n := builtinName path then
            if aggName n then
              need (outer.isEmpty && !["cmin","cmax"].contains field)
              return ← requireSome (aggregate rs n [{base := .catalogAtom .anonymousRecord, direct := keys, free := keys}] [])
          return {base := if path.getLast? == some "to_jsonb" then .jsonb else .json, free := keys, direct := keys}
      let ts ← args.mapM visit
      need (path.all TableNamespace.idOK && ts.length ≤ 100)
      if let some (.noRoutine _) := QueryLookup.callFailure path args false then
        need (ts.all fun t => ![.catalogAtom .anonymousRecord,.catalogAtom .pgStatistic].contains t.base)
        return ← reject "42883"
      let n ← requireSome (builtinName path)
      if generatedCoercionFunctions.contains n || n == "to_date" then
        return ← fixedScalar path args ts
      if n == "has_column_privilege" && ts.map (·.base) == [oid,.int32,.text] then
        return ← reject "42883"
      if aggName n then
        signatureCheck n ts
        if outer.isEmpty && ts.any (·.aggregate) then return ← reject "42803"
        return ← requireSome (aggregate rs n ts [])
      -- oidvector and int2vector expose array elements. The second
      -- argument is a dimension number, independent of the array's values.
      if ["array_length","array_lower","array_upper"].contains n then
        if let [arr,dim] := ts then
          if arr.unknown && dim.base == .int32 then return ← reject "42804"
        if let [_,.literal (.text raw)] := args then
          let [arr,_] := ts | outside
          need (element? arr.base).isSome
          match LiteralInput.classify .int32 raw with
          | .accepted => return collect .int32 ts
          | .refused state =>
            need (raw.length ≤ 8 || raw.toList.all Char.isDigit)
            return ← reject state
          | .outside => outside
      if n == "format_type" && args[1]? == some .null then
        let [x,_] := ts | outside
        need (x.base == oid)
        return collect .text ts
      if n == "obj_description" || n == "shobj_description" then
        let [x,.literal (.text _)] := args | outside
        let some tt := ts.head? | outside
        need (oidLike tt.base && (x matches .column ..))
        return collect .text ts
      if n == "pg_wal_lsn_diff" || n == "pg_replication_origin_advance" then
        let [_,.literal (.text s)] := args | outside
        let [a,_] := ts | outside
        let diff := n == "pg_wal_lsn_diff"
        need (if diff then a.base == .catalogAtom .pgLsn else textual a.base)
        lsn s
        return collect (if diff then .numeric [] else .catalogAtom .voidResult) ts
      if n == "acldefault" then
        let [a,b] := ts | outside
        need ((a.unknown || a.base == charType) && b.base == oid)
        return collect (.array (.catalogAtom .aclitem)) ts
      return collect (← requireSome (scalarCall extended n (ts.map (·.base)))) ts
    | .aggregate fn a false =>
      need (fn == .min || fn == .max)
      let x ← visit a
      if extended && integral x.base then
        let localKey := fun (k : Key) => rs.any (·.1 == k.1)
        need (!x.aggregate && x.direct.any localKey)
        return {base := x.base, aggregate := true, free := x.free.filter (!localKey ·)}
      requireSome (aggregate rs (if fn == .min then "min" else "max") [x] [])
    | .countAll => return {base := .int64, aggregate := true, nullable := false}
    | .pgScalar (.appliedWindow (.inline _)) (.call path [a] :: _) =>
      -- PostgreSQL must derive the function result before it analyzes
      -- the inline partition and ordering clauses.
      need (builtinName path == some "array_agg")
      let t ← visit a
      need (t.base == .catalogAtom .nodeTree)
      reject "42704"
    | .pgScalar (.orderedCall path pos orders) xs =>
      let name ← requireSome (builtinName path)
      need (pos.all Option.isNone && orders.all (fun k => k.direction matches .basic _) &&
        xs.length == pos.length + orders.length)
      let args ← (xs.take pos.length).mapM visit
      signatureCheck name args
      let keys ← (xs.drop pos.length).mapM visit
      requireSome (aggregate rs name args keys)
    | .pgScalar (.quantifiedCall .distinct path [none] ord) (a :: keys) =>
      need (ord.length == keys.length && keys.all (· == a) &&
        ord.all (fun k => k.direction matches .basic _))
      let x ← visit a
      need (comparable x.base || x.base == .jsonb)
      requireSome (aggregate rs (← requireSome (builtinName path)) [x] [])
    | .filteredAggregate a predicate =>
      match a with
      | .call path _ => need ((builtinName path).any aggName)
      | .pgScalar (.orderedCall ..) _ | .pgScalar (.quantifiedCall ..) _ | .countAll => pure ()
      | _ => outside
      let x ← visit a
      let y ← visit predicate
      if outer.isEmpty && x.aggregate && y.aggregate && y.base == .bool then return ← reject "42803"
      -- A correlated EXISTS has already resolved its own query level.
      -- Its remaining references must all belong to this aggregate.
      need (x.aggregate && x.free.isEmpty && !y.aggregate &&
        (!y.child || (extended && a == .countAll && (predicate matches .exists _))) && y.base == .bool &&
        y.free.all (fun k => rs.any (·.1 == k.1)))
      return x
    | .exists q =>
      -- A lone table's wildcard has a complete live descriptor. EXISTS
      -- consumes no output columns. Keep every clause and the full range
      -- binding, and require the expanded list to be unobservable.
      let probe := match q with
        | ⟨.select ⟨[.all none none],some (src@(.table ..)),w,[],none,false,[]⟩,
            [],false,[],none,none,[],false⟩ =>
          Advanced.Query.mk (.select {items := [],source := some src,whereClause := w}) [] false [] none none [] false
        | _ => q
      let child ← sub probe
      return {base := .bool, nullable := false, free := child.remote, child := true}
    | .scalarQuery q =>
      let child ← sub q
      let [x] := child.columns | reject "42601"
      return {base := x.type.base, coll := x.collation, free := child.remote, child := true}
    | .arrayQuery q =>
      let child ← sub q
      let [x] := child.columns | outside
      if x.type.base == .catalogAtom .nodeTree then return ← reject "42704"
      -- ARRAY(subquery) adds a dimension to an array result, leaving its
      -- PostgreSQL type OID unchanged. Rectangularity is checked at runtime.
      if extended && x.type.base.isArray then
        return {base := x.type.base, coll := x.collation, free := child.remote, child := true}
      need ((comparable x.type.base || x.type.base == .jsonb || x.type.base == .json) && x.type.base != oidVector)
      return {base := .array x.type.base, coll := x.collation, free := child.remote, child := true}
    | _ => outside

private structure Source where
  rows : Sources
  /-- Physical heaps contribute system columns to lookup, never to '*'. -/
  heaps : List (Name × Name) := []
  remote : List Key := []

private def Source.scope (source : Source) : Sources :=
  source.rows.map fun (n,cols) =>
    (n, if source.heaps.any (·.1 == n) then cols ++ heapFields else cols)

private def nullable (rows : Sources) : Sources :=
  rows.map fun (r,cols) => (r,cols.map nullableColumn)

private def fromCall (extended : Bool) (name rangeName : Name) (args : List Value) : Check (List OutputColumn) := do
  let col := fun n t => OutputColumn.mk n ⟨t,true⟩ t.defaultCollation
  match name,args.map (·.base) with
  | "generate_series",[ScalarType.int32,ScalarType.int32] => return [col rangeName .int32]
  | "generate_series",[ScalarType.smallInt,ScalarType.int32]
  | "generate_series",[ScalarType.int32,ScalarType.smallInt] =>
    need extended
    return [col rangeName .int32]
  | "generate_subscripts",[.array _,.int32] =>
    need extended
    return [col rangeName .int32]
  | "unnest",[a] =>
    let t ← requireSome (arrayBase a)
    return [col rangeName t]
  | "unnest",ts =>
    need (ts.length ≥ 2 && ts.length ≤ 32)
    ts.mapM fun a => do return col "unnest" (← requireSome (arrayBase a))
  | "aclexplode",[.array (.catalogAtom .aclitem)] =>
    return [col "grantor" oid,col "grantee" oid,col "privilege_type" .text,col "is_grantable" .bool]
  | "pg_tablespace_databases",[.catalogAtom .oid] => return [col rangeName oid]
  | "pg_mcv_list_items",[.catalogAtom .anyarray] => reject "42883"
  | "regexp_matches",[.text,.text,.text] => return [col rangeName (.array .text)]
  | "ts_token_type",[.catalogAtom .oid] =>
    return [col "tokid" .int32,col "alias" .text,col "description" .text]
  | _,_ => outside

/-- Table functions in FROM can see preceding sources even without the
LATERAL keyword. Join predicates only see their two children. A derived
query is checked without preceding sources unless explicitly lateral. -/
private def ranges (extended : Bool) (derived : Sources → Advanced.Query → Check Projection) (env outer : Sources) :
    Nat → Sources → Advanced.From → Check Source
  | 0,_,_ => outside
  | _+1,_,.table n alias [] ns => do
    let key := alias.getD n
    if extended && ns == some "public" && TableNamespace.idOK n then return ← reject "42P01"
    need (ns.all (· == "pg_catalog") && TableNamespace.idOK key)
    if ns.isNone then
      if let some (_,cols) := env.find? (·.1 == n) then return { rows := [(key,cols)] }
    if !relationNames.contains n && TableNamespace.idOK n then return ← reject "42P01"
    let desc ← requireSome (catalog.find? (·.name == n))
    let fields := desc.fields.map fun f => OutputColumn.mk f.name ⟨f.base,f.nullable⟩ f.collation
    return {rows := [(key,fields)], heaps := if desc.kind == "r" then [(key,n)] else []}
  | _+1,_,.derived ⟨.values [fields],[],false,[],none,none,[],false⟩ alias names false => do
    -- A closed singleton VALUES row needs no common-type search across
    -- rows. Use only the explicit aliases and preserve each field type.
    need (fields.length == names.length && fields.length ≤ 1600 && !fields.isEmpty &&
      (alias :: names).all TableNamespace.idOK && names.eraseDups == names &&
      fields.all (· matches .cast (.literal (.text _)) ⟨.text,[]⟩ | .array _))
    let ts ← fields.mapM (expr extended [] [] (fun _ => outside) 32)
    need (ts.all fun t => !t.aggregate && !t.child && (t.base == .text || t.base == .array .text))
    return {rows := [(alias,(names.zip ts).map fun (n,t) => ⟨n,⟨t.base,t.nullable⟩,t.coll⟩)]}
  | _+1,prior,.derived q alias [] lateral => do
    need (TableNamespace.idOK alias && distinct (prior ++ outer))
    let d ← derived (if lateral then prior ++ outer else outer) q
    need (!d.columns.isEmpty)
    return {rows := [(alias,d.columns)],remote := d.remote}
  | _+1,prior,.rangeFunction (.call path args) alias names _ ord => do
    let name ← requireSome (builtinName path)
    need (path.length == 1 || args.length == 1 || name != "unnest")
    let rangeName := alias.getD name
    need (TableNamespace.idOK rangeName && names.all TableNamespace.idOK)
    let external := outer.filter fun r => !prior.any (·.1 == r.1)
    let a ← args.mapM (expr extended prior external (fun _ => outside) 32)
    need (a.all fun x => !x.aggregate && !x.child)
    let cols ← fromCall extended name rangeName a
    let cols := if ord then cols ++ [⟨"ordinality",⟨.int64,false⟩,none⟩] else cols
    need (names.length ≤ cols.length)
    return {rows := [(rangeName,renameOutput names cols)],remote := a.flatMap (·.free)}
  | fuel+1,prior,.join k l r cond => do
    need (k == .inner || k == .left || k == .cross)
    let a ← ranges extended derived env outer fuel prior l
    let b ← ranges extended derived env outer fuel (prior ++ a.scope) r
    let both := a.scope ++ b.scope
    unless distinct both do return ← reject "42712"
    let other := outer.filter fun row => !both.any (·.1 == row.1)
    let keys ← match cond with
      | .on predicate => do
        need (k == .inner || k == .left)
        let v ← expr extended both other (fun _ => outside) 64 predicate
        need (!v.aggregate)
        boolean v
        pure v.free
      | .none | .comma => do need (k == .cross); pure []
      | _ => outside
    let right := if k == .left then nullable b.rows else b.rows
    return ⟨a.rows ++ right,a.heaps ++ b.heaps,a.remote ++ b.remote ++ keys⟩
  | _,_,_ => outside

private def label : Advanced.Expr → Option Name
  | .countAll => some "count"
  | .aggregate .min .. => some "min"
  | .aggregate .max .. => some "max"
  | .pgScalar (.orderedCall p ..) _ | .pgScalar (.quantifiedCall _ p ..) _ => builtinName p
  | .filteredAggregate e _ | .collate e _ => label e
  | .cast e t => do
    let inherited ← label e
    if (e matches .aggregate .. | .pgScalar (.orderedCall ..) _ | .pgScalar (.quantifiedCall ..) _ | .countAll |
        .filteredAggregate ..) then return inherited
    return outputName (.cast e t) none
  | .scalarQuery _ => none
  | e => do guard (!labelNeedsSubquery e); return outputName e none

private def itemLabel (e : Advanced.Expr) : Option Name := do
  if let .scalarQuery q := e then
    let .select s := q.body | none
    let [.expression target a] := s.items | none
    return ← a <|> label target
  label e

private def key (rs : Sources) (targets : List Advanced.SelectItem) (e : Advanced.Expr) : Check Key := do
  let .column q n none := e | outside
  -- GROUP BY can fall back to a result label on a missing input.
  let source ← match bind rs [] q n with
    | .ok x => pure x
    | .error (some "42703") => do
      need (q.isNone && targets.all (· matches .expression ..))
      let [(.expression (.column ns field none) _)] := targets.filter (fun target =>
          match target with
          | .expression arg alias => (alias <|> itemLabel arg) == some n
          | _ => false) | outside
      bind rs [] ns field
    | _ => outside
  let x := source
  need (comparable x.base)
  let [k] := x.free | outside
  return k

private def sortValue (extended : Bool) (rs outer : Sources) (items : List (OutputColumn × Value)) (order : Advanced.OrderBy)
    (isDistinct : Bool) : Check Value := do
  need (order.direction matches .basic _)
  match order.expr with
  | .literal (.int n) =>
    need (n > 0)
    need (n ≤ 2147483647)
    let some (_,term) := items[n-1]? | reject "42P10"
    if term.base == .json then return ← reject "42883"
    need (comparable term.base || (extended && term.base == .array oid))
    return term
  | .column none name none =>
    let named := items.filter (·.1.name == name)
    if !named.isEmpty then
      let [(_,term)] := named | outside
      need (comparable term.base || (extended && term.base == .array oid))
      return term
  | _ => pure ()
  need (!isDistinct && (order.expr matches .column .. | .collate (.column ..) _))
  if let .collate (.column q n none) path := order.expr then
    let t ← bind rs outer q n
    if t.base == .catalogAtom .pgMcvList && path == ["C"] then return t
  let x ← expr extended rs outer (fun _ => outside) 8 order.expr
  need (comparable x.base)
  return x

private def grouped (active : Key → Bool) (keys : List Key) (terms : List Value) : Bool :=
  terms.all fun t => t.free.all (fun k => !active k || keys.contains k)

/-- Every unaggregated field from this query level occurs in the resolved
grouping keys. Output aliases and fields of homonymous outer scopes do not
discharge this premise. -/
private theorem grouped_local {active : Key → Bool} {keys : List Key} {terms : List Value}
    (ok : grouped active keys terms = true) {v : Value} (item : v ∈ terms)
    {k : Key} (free : k ∈ v.free) (here : active k = true) : k ∈ keys := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp ok _ item) _ free
  simpa [here] using yes

private def heapKeys (src : Source) (keys : List Key) : List Key :=
  keys ++ src.heaps.flatMap fun (r,t) =>
    if ["pg_type","pg_proc","pg_namespace","pg_class"].contains t && keys.contains (r,"oid") then
      ((src.scope.find? (·.1 == r)).map Prod.snd).getD [] |>.map fun c => (r,c.name)
    else []

private def project (extended : Bool) (src : Source) (outer : Sources) (child : Advanced.Query → Check Projection)
    (item : Advanced.SelectItem) : Check (List (OutputColumn × Value)) := do
  match item with
  | .expression e alias =>
    need (alias.all TableNamespace.idOK)
    let v ← match e with
      | .call path [arg] => do
        if builtinName path == some "unnest" then
          let a ← expr extended src.scope outer child 96 arg
          -- An SRF in a target list retains its argument dependencies.
          -- This does not confer the same permission inside WHERE.
          need (!a.aggregate && !a.child && (a.base == .catalogAtom .int2vector || a.base == oidVector))
          pure (collect (← requireSome (arrayBase a.base)) [a])
        else expr extended src.scope outer child 96 e
      | _ => expr extended src.scope outer child 96 e
    let name ← requireSome (alias <|> itemLabel e)
    return [(OutputColumn.mk name ⟨v.base,v.nullable⟩ v.coll,v)]
  | .all q none =>
    let selected := src.rows.filter fun (r,_) => q.all (· == r)
    if selected.isEmpty then
      need (q.isSome && outer.isEmpty)
      return ← reject "42P01"
    return selected.flatMap fun (r,cols) =>
      cols.map fun c => (c,{base := c.type.base,nullable := c.type.nullable,coll := c.collation, free := [(r,c.name)],direct := [(r,c.name)]})
  | _ => outside

/-- UNION ALL resolves its columns positionally. Name and text are
mutually coercible, so in this pair the first concrete type wins. -/
private def combineColumns (a b : OutputColumn) : Check OutputColumn := do
  let x := a.type.base
  let y := b.type.base
  let t ← if x == y then pure x
    else if textual x && textual y then pure x
    else if [.smallInt,.int32].contains x && [.smallInt,.int32].contains y then pure .int32
    else if [oid,.int32].contains x && [oid,.int32].contains y then pure oid
    else outside
  let coll := if a.collation == b.collation then a.collation
    else if a.collation == some .c || b.collation == some .c then some .c else t.defaultCollation
  return ⟨a.name,⟨t,a.type.nullable || b.type.nullable⟩,coll⟩

private def query (extended : Bool) : Nat → Sources → Sources → Advanced.Query → Check Projection
  | 0,_,_,_ => outside
  | fuel+1,env,outer,q => do
    if let .set .union true l r := q.body then
      need (q.ctes.isEmpty && !q.recursive && (q.orderBy.isEmpty || extended) && q.locking.isEmpty &&
        q.limit.isNone && q.offset.isNone)
      let a ← query extended fuel env outer l
      let b ← query extended fuel env outer r
      need (a.columns.length == b.columns.length)
      let resolve := fun (branch : Advanced.Query) (i : Nat) (c other : OutputColumn) => Id.run do
        if let .select s := branch.body then
          if s.items.all (· matches .expression ..) then
            if let some (.expression .null _) := s.items[i]? then
              return OutputColumn.mk c.name ⟨other.type.base,true⟩ other.collation
            if extended && other.type.base == .array .text then
              if let some (.expression (.literal (.text "{}")) _) := s.items[i]? then
                return OutputColumn.mk c.name ⟨other.type.base,false⟩ other.collation
            if let some (.expression (.literal (.text _)) _) := s.items[i]? then
              if other.type.base == .name then return OutputColumn.mk c.name ⟨.name,false⟩ other.collation
        return c
      let cols ← (a.columns.zip b.columns).zipIdx.mapM fun ((x,y),i) =>
        combineColumns (resolve l i x y) (resolve r i y x)
      for order in q.orderBy do
        let .literal (.int n) := order.expr | outside
        need (n > 0 && n ≤ 2147483647 && (order.direction matches .basic _))
        let some c := cols[n-1]? | return ← reject "42P10"
        need (comparable c.type.base)
      return ⟨cols,a.remote ++ b.remote⟩
    let .select s := q.body | outside
    let page := fun (e : Advanced.Expr) => match e with
      | .literal (.int n) => decide (n ≤ 2147483647)
      | _ => false
    need (!q.recursive && q.locking.isEmpty && q.limit.all page && q.offset.all page && s.having.isNone)
    need (q.ctes.isEmpty || outer.isEmpty)
    let mut ctes := env
    for c in q.ctes do
      need (c.options == {} && TableNamespace.idOK c.name &&
        !ctes.any (·.1 == c.name) && !relationNames.contains c.name)
      let result ← query extended fuel ctes [] c.query
      need (result.remote.isEmpty && c.columns.length ≤ result.columns.length &&
        c.columns.all TableNamespace.idOK)
      ctes := (c.name,renameOutput c.columns result.columns) :: ctes
    let src ← match s.source with
      | some f => ranges extended (query extended fuel ctes) ctes outer 64 [] f
      | none => pure {rows := []}
    let rs := src.scope
    -- A local alias masks the outer range of the same name.
    let outer := outer.map fun (n,cols) =>
      if rs.any (·.1 == n) then ("",cols) else (n,cols)
    need (distinct (rs ++ outer))
    let child := query extended fuel ctes (rs ++ outer)
    let items := (← s.items.mapM (project extended src outer child)).flatten
    need (items.length + q.orderBy.length + s.groupBy.length ≤ 1664)
    let whereTerm ← s.whereClause.mapM (expr extended rs outer child 96)
    if let some t := whereTerm then
      need (!t.aggregate)
      boolean t
    let orders ← q.orderBy.mapM (fun o => sortValue extended rs outer items o s.distinct)
    let groups ← s.groupBy.mapM (key rs s.items)
    need (s.distinctOn.isEmpty && (!s.distinct || items.all (fun i => comparable i.2.base)))
    let terms := items.map Prod.snd ++ orders
    let allTerms := terms ++ whereTerm.toList
    need (!rs.isEmpty || allTerms.any (fun t => t.child || !t.free.isEmpty) ||
      (s.items.length > 1 && s.items.any (· matches .expression (.contextValue .currentSchema) _ |
        .expression (.call ["current_schema"] []) _)))
    let active := fun (k : Key) => rs.any (·.1 == k.1)
    if !groups.isEmpty || terms.any (·.aggregate) then
      unless grouped active (heapKeys src groups) terms do
        -- For nonempty groups only assert a missing functional dependency
        -- on relations whose complete primary key is covered by heapKeys.
        need (outer.isEmpty && (!terms.any (·.child)) && s.distinctOn.isEmpty && !s.distinct &&
          (groups.isEmpty || src.heaps.all fun (_,n) =>
            ["pg_type","pg_proc","pg_namespace","pg_class"].contains n))
        return ← reject "42803"
    let remote := (src.remote ++ allTerms.flatMap (·.free)).filter (!active ·)
    return ⟨items.map Prod.fst,remote⟩

private def information (q : Advanced.Query) : Check Projection := do
  let ⟨.select s,[],false,orders,none,none,[],false⟩ := q | outside
  let some (.table n alias [] (some "information_schema")) := s.source | outside
  let name := alias.getD n
  need (TableNamespace.idOK name && s.whereClause.isNone && !s.distinct && s.distinctOn.isEmpty &&
    s.having.isNone && s.groupBy.isEmpty)
  let d ← requireSome (SystemRelations.informationViews.find? (·.name == n))
  match s.items,orders with
  | [.all (some a) none],[] => need (a != name); reject "42P01"
  | [.all none none],[k] =>
    let .literal (.int i) := k.expr | outside
    need (i > d.fields.length && i ≤ 2147483647 && (k.direction matches .basic _))
    reject "42P10"
  | [.expression (e@(.cast (.column ns attr none) ⟨.named schema "oid",[]⟩)) a],[] =>
    need (schema.all (· == "pg_catalog") && ns.all (· == name) && a.all TableNamespace.idOK)
    let f ← requireSome (d.fields.find? (·.name == attr))
    need (f.base matches .varchar _ | .name)
    return ⟨[⟨outputName e a,⟨oid,f.nullable⟩,none⟩],[]⟩
  | _,_ => outside

/-- A missing built-in signature can precede discovery of a stock
subquery. Also handle closed singleton VALUES preceding a LATERAL
aggregate. This gate does not discharge any analysis obligation. -/
def supplemental (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  if s.source.isNone then
    return s.items.any (· matches .expression (.contextValue .currentSchema) _ |
      .expression (.call ["current_schema"] []) _) ||
      (Advanced.queryTableReferences 1024 q).any (fun (ns,n) =>
        ns.all (· == "pg_catalog") && relationNames.contains n)
  return s.source.any fun
    | .join .cross (.derived ⟨.values [_],[],false,[],none,none,[],false⟩ _ _ false) (.derived _ _ _ true) sep =>
      (sep matches .none | .comma)
    | _ => false

private def analyze (extended : Bool) (q : Advanced.Query) : Check Projection := do
  if let .select s := q.body then
    if s.source.any (· matches .table _ _ _ (some "information_schema")) then return ← information q
    if !s.distinctOn.isEmpty then
      -- A composite with a polymorphic anyarray field cannot supply a
      -- grouping operator. Exclude references resolved as real columns.
      let ⟨.select _,[],false,[],none,none,[],false⟩ := q | outside
      let some (.table table alias [] ns) := s.source | outside
      let [.column none name none] := s.distinctOn | outside
      let [.all none none] := s.items | outside
      need (ns.all (· == "pg_catalog") && alias.getD table == name &&
        s.groupBy.isEmpty && s.whereClause.isNone && s.having.isNone)
      let d ← requireSome (catalog.find? (·.name == table))
      need (!heapFields.any (·.name == name) && !["cmin","cmax"].contains name &&
        !d.fields.any (·.name == name) && d.fields.any (·.base == .catalogAtom .anyarray))
      return ← reject "42883"
  query extended 12 [] [] q

private def evaluateWith (extended : Bool) (q : Advanced.Query) : Option (Except String (List OutputColumn)) :=
  match analyze extended q with
  | .ok r => if r.remote.isEmpty then some (.ok r.columns) else none
  | .error (some code) => some (.error code)
  | .error none => none

def evaluate (q : Advanced.Query) := evaluateWith false q

/-- The named whole row is the relation's catalog composite type. Its
identity survives aliases, unlike a scalar assignment of type record. -/
structure Composite where
  relation : SystemRelations.Descriptor
  label : Name

private def whole (q : Advanced.Query) : Option Composite := do
  let ⟨.select s,[],false,[],none,none,[],false⟩ := q | none
  let some (.table n alias [] ns) := s.source | none
  let [.expression (.column none field none) a] := s.items | none
  guard (s.whereClause.isNone && !s.distinct && s.distinctOn.isEmpty &&
    s.groupBy.isEmpty && s.having.isNone && ns.all (· == "pg_catalog") &&
    a.all TableNamespace.idOK && field == alias.getD n && TableNamespace.idOK field &&
    !heapFields.any (·.name == field) && !["cmin","cmax"].contains field)
  let desc ← catalog.find? (·.name == n)
  guard (!desc.fields.any (·.name == field))
  return ⟨desc,a.getD field⟩

def composite? (q : Advanced.Query) : Option {row // whole q = some row} :=
  match whole q with
  | none => none
  | some row => some ⟨row,rfl⟩

/-- Every accepted ordinary projection comes from a completed analysis.
No column binding remains to be discharged by an enclosing query. -/
private theorem projection_closed {q : Advanced.Query} {cols : List OutputColumn}
    {extended : Bool} (h : evaluateWith extended q = some (.ok cols)) :
    ∃ r : Projection, analyze extended q = .ok r ∧ r.columns = cols ∧ r.remote = [] := by
  unfold evaluateWith at h
  cases hc : analyze extended q with
  | error e => cases e <;> simp [hc] at h
  | ok r =>
    cases hr : r.remote with
    | cons k ks => simp [hc, hr] at h
    | nil =>
      exact ⟨r, rfl, by simpa [hc, hr] using h, hr⟩

def failureDetail : String → String
  | "3F000" => "An input schema name is absent from the initial catalog"
  | "42P01" => "A table or range variable is absent from the initial namespace"
  | "42702" => "More than one input exposes this field"
  | "42703" => "A referenced field is absent from the visible rows"
  | "42712" => "A relation alias is already in use"
  | "42P10" => "The sort position is outside the projection"
  | "42601" => "A scalar subquery must return exactly one column"
  | "42803" => "Invalid aggregate nesting or an ungrouped local column"
  | "42804" => "A Boolean context or polymorphic input has incompatible type"
  | "42809" => "An ordinary function cannot have an aggregate sort list"
  | "42846" => "The stock types do not permit this cast"
  | "42725" => "The operand types do not determine a unique overload"
  | "22P02" => "The selected type rejects the constant input"
  | "22003" => "The constant input is outside its inferred numeric range"
  | "42704" => "A required type or registry object is missing"
  | _ => "No applicable stock routine, operator or grouping identity"

structure Certificate (q : Advanced.Query) where
  result : Except String (List OutputColumn)
  derived : evaluate q = some result

def check? (q : Advanced.Query) : Option (Certificate q) :=
  match h : evaluate q with
  | none => none
  | some c => some ⟨c,h⟩

/-- An additional stock-only derivation, guarded by failure of the original
projection calculus. The caller must also preserve prior decisions of other
contracts, and supply an unshadowed catalog with empty public schema. -/
structure ExtendedCertificate (q : Advanced.Query) where
  result : Except String (List OutputColumn)
  prior : evaluate q = none
  derived : evaluateWith true q = some result

def extended? (q : Advanced.Query) : Option (ExtendedCertificate q) :=
  match old : evaluate q with
  | some _ => none
  | none => match h : evaluateWith true q with
    | none => none
    | some result => some ⟨result,old,h⟩

end SQLean.InitialCatalog.CatalogSelect
