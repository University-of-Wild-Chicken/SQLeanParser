import SQLean.SelectContract.RangeProjection
import SQLean.SelectContract.TypeProjection

/-! Elaborate the required public declarations at *all* the range sites,
including each member of ROWS FROM. The elaboration checks any extra input
actions, then uses the ordinary descriptor judgment on the original tree
with the resulting site-specific effective input and result descriptors. -/
namespace SQLean.SelectContract.RangeActions
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-range-actions-v0.1"

def conditions := [
  "Each listed positional call resolves unambiguously to its reported public declaration with the stated inputs, output layout and set property. Require no shadowing, competing overloads, defaults or variadics except as declared.",
  "Use PostgreSQL 16.15 stock casts, functions, operators, type identities, collations and array and range relationships. Require each named regclass dependency visible on the current path and the stated extension inputs unmodified.",
  "For an incompatible site the signature is the complete candidate inventory at that site. Require no alternate coercion, type-name cast or parser hook.",
  "Effective inputs describe analysis at these sites only. Check privileges, returned rows, function bodies, remote resources and execution separately."]

structure Binding where
  entry : EffectiveTableFunction
  many : Bool
  formals : List String
  action : String
  relation : Option String := none
  deriving Inhabited, DecidableEq

private def signature (name : String) (args : List ScalarType) (result : TableFunctionResult)
    (many := true) : Binding :=
  ⟨⟨"public", name,true,args.map ScalarType.dataType,result⟩,many,
    args.map (·.dataType.toSql),"positional",none⟩

private def scalar (name : String) (args : List ScalarType) (out : ScalarType)
    (many := true) (label : Option Name := none) : Binding :=
  signature name args (.scalar out.dataType label) many

private def fields (name : String) (args : List ScalarType) (out : List (Name × ScalarType))
    (many := true) : Binding :=
  signature name args (.composite (out.map fun (n,t) => ⟨n,⟨t.dataType,false,false,[]⟩,none,0⟩)) many

private def integers (names : List Name) : List (Name × ScalarType) := names.map (·,.int32)

/-- Each entry describes a declaration, independently of the target list,
aliases, ordinality, column definitions or argument expressions. -/
def positional : List Binding :=
  let row : List (Name × ScalarType) := [("rngfuncid",.int32),("rngfuncsubid",.int32),("rngfuncname",.text)]
  let data : List (Name × ScalarType) := [("rowid",.text),("rowdt",.timestamp []),
    ("temperature",.int32),("test_result",.text),("test_startdate",.timestamp []),("volts",.doublePrecision)]
  let users : List (Name × ScalarType) := [("userid",.text),("seq",.int32),("email",.text),
    ("moredrop",.int32),("enabled",.bool)]
  [fields "rngfunct" [.int32] (integers ["rngfuncid","f2"]),
   scalar "getrngfunc1" [.int32] .int32 false,
   scalar "getrngfunc2" [.int32] .int32,
   scalar "getrngfunc3" [.int32] .text,
   fields "getrngfunc4" [.int32] row false,
   fields "getrngfunc5" [.int32] row,
   signature "getrngfunc6" [.int32] .record false,
   signature "getrngfunc7" [.int32] .record,
   scalar "getrngfunc8" [.int32] .int32 false,
   fields "getrngfunc9" [.int32] row false,
   fields "rngfunc_sql" [.int32,.int32] [("i",.int32),("s",.int64)],
   fields "rngfunc_mat" [.int32,.int32] [("i",.int32),("s",.int64)],
   scalar "rngfunc" [.int32] .int32 false (some "f2"),
   scalar "rngfunc" [] .int32 true (some "a"),
   fields "rngfuncr" [.int32] [("f2",.int32),("column2",.text)] false,
   fields "rngfuncb" [.int32,.int32] [("f2",.int32),("column2",.text)] false,
   scalar "insert_tt2" [.text,.text] .int32,
   fields "get_first_user" [] users false, fields "get_users" [] users,
   scalar "rngfuncbar" [] .text,
   signature "testrngfunc" [] .record,
   fields "crosstab_out" [.text] (["rowid","att1","att2","att3"].map (·,.text)),
   fields "crosstab_out" [.text,.text] data, fields "crosstab_named" [.text,.text] data,
   fields "chkrolattr" [] [("role",.name),("rolekeyword",.text),("canlogin",.bool),("replication",.bool)],
   fields "chksetconfig" [] [("db",.name),("role",.name),("rolkeyword",.text),("setconfig",.array .text)],
   fields "chkumapping" [] [("umname",.name),("umserver",.name),("umoptions",.array .text)],
   scalar "functest_sri1" [] .int32, scalar "functest_sri2" [] .int32,
   fields "compare_relfilenode_part" [.text] [("relname",.name),("relkind",.catalogAtom .internalChar),("state",.text)],
   fields "mki4" [.int32] [("f1",.int32)] false,
   fields "hash_join_batches" [.text] (integers ["original","final"]),
   fields "test_table_func_rec" [] (integers ["a"]), fields "test_table_func_row" [] (integers ["a"]),
   scalar "test_ret_set_scalar" [.int32,.int32] .int32,
   signature "test_ret_rec_dyn" [.int32] .record false, signature "test_ret_set_rec_dyn" [.int32] .record,
   scalar "sc_test" [] .int32,
   fields "ret_query1" [] (integers ["column1","column2"]),
   fields "ret_query2" [.int32] [("x",.text),("y",.int32),("z",.bool)],
   scalar "return_dquery" [] .int32,
   fields "returnqueryf" [] (integers ["a","b","c","d"]),
   fields "tftest" [.int32] (integers ["a","b"]),
   scalar "rttest" [] .int32, scalar "leaker_1" [.bool] .int32 false,
   fields "conflict_test" [] [("q1",.int64),("q2",.int64)],
   fields "get_from_partitioned_table" [.int32] [("a",.int32),("b",.text)] false,
   scalar "list_partitioned_table" [] .int32,
   scalar "testpolym" [.int32] .int32 true (some "a"),
   scalar "explain_parallel_sort_stats" [] .text, scalar "explain_sq_limit" [] .text,
   scalar "f1" [.int32] .int32 false (some "j"),
   fields "get_all_persons" [] [("id",.int32),("name",.text)],
   signature "pg_buffercache_pages" [] .record] ++
   ["1a","1b","2a","2b"].map fun suffix =>
     fields ("unbounded_syntax_test" ++ suffix) [.int32] (integers ["a","b","c"])

private def specialized (b : Binding) (formals : List String) (action : String)
    (relation : Option String := none) := {b with formals,action,relation}

private def simpleName (s : String) : Bool :=
  0 < s.length && s.length ≤ 63 && s.toList.all (fun c => c.isLower || c.isDigit || c == '_') &&
    s.toList.head?.any (fun c => c.isLower || c == '_')

private def relationCall (n rel : String) (other : List ScalarType) : Option Binding := do
  guard (simpleName rel)
  let args := ScalarType.text :: other
  let flags : List (Name × ScalarType) := [("all_visible",.bool),("all_frozen",.bool)] ++
    (if n == "pg_visibility" then [("pd_all_visible",.bool)] else [])
  let b ← match n,other with
    | "pg_freespace",[] => some (fields n args [("blkno",.int64),("avail",.smallInt)])
    | "pg_freespace",[_] => some (scalar n args .smallInt false)
    | "pg_visibility",[] | "pg_visibility_map",[] => some (fields n args (("blkno",.int64)::flags))
    | "pg_visibility",[_] | "pg_visibility_map",[_] => some (fields n args flags false)
    | "pg_visibility_map_summary",[] => some (fields n args [("all_visible",.int64),("all_frozen",.int64)] false)
    | "pg_check_frozen",[] => some (fields n args [("t_ctid",.catalogAtom .tid)])
    | "pgstatginindex",[] => some (fields n args [("version",.int32),("pending_pages",.int32),
        ("pending_tuples",.int64)] false)
    | "pgstathashindex",[] => some (fields n args ([("version",.int32)] ++
        (["bucket_pages","overflow_pages","bitmap_pages","unused_pages","live_items","dead_items"].map (·,.int64)) ++
        [("free_percent",.doublePrecision)]) false)
    | _,_ => none
  return specialized b ("REGCLASS" :: other.map (fun _ => "BIGINT")) "visible-regclass" (some rel)

private def lsn (s : String) : Bool :=
  let parts := s.splitOn "/"
  parts.length == 2 && parts.all fun p => 1 ≤ p.length && p.length ≤ 8 &&
    p.toList.all fun c => c.isDigit || "ABCDEFabcdef".toList.contains c

private def walCall (n : String) (args : List Advanced.Expr) : Option Binding := do
  let count := if n == "pg_get_wal_record_info" then 1 else 2
  guard (args.length == count && args.all fun | .literal (.text t) => lsn t | _ => false)
  let ts := List.replicate count ScalarType.text
  let heads : List (Name × ScalarType) := ["start_lsn","end_lsn","prev_lsn"].map (·,.catalogAtom .pgLsn)
  let common : List (Name × ScalarType) := [("xid",.catalogAtom .xid),("resource_manager",.text),
    ("record_type",.text),("record_length",.int32),("main_data_length",.int32)]
  let layout ← match n with
    | "pg_get_wal_record_info" | "pg_get_wal_records_info" =>
      some (heads ++ common ++ [("fpi_length",.int32),("description",.text),("block_ref",.text)])
    | "pg_get_wal_block_info" =>
      some (heads ++ [("block_id",.smallInt),("reltablespace",.catalogAtom .oid),
          ("reldatabase",.catalogAtom .oid),("relfilenode",.catalogAtom .oid),
          ("relforknumber",.smallInt),("relblocknumber",.int64)] ++ common ++
          [("block_data_length",.int32),("block_fpi_length",.int32),("block_fpi_info",.array .text),
           ("description",.text),("block_data",.bytea),("block_fpi_data",.bytea)])
    | "pg_get_wal_stats" => some ([("resource_manager/record_type",.text)] ++
        (["count","record_size","fpi_size","combined_size"].flatMap (fun k =>
          [(k,.int64),(k ++ "_percentage",.doublePrecision)])))
    | _ => none
  let defaults := n == "pg_get_wal_stats" || n == "pg_get_wal_block_info"
  return specialized (fields n ts layout (count == 2))
    (List.replicate count "PG_LSN" ++ if defaults then ["BOOLEAN"] else [])
    (if defaults then "pg-lsn-default-last" else "pg-lsn")

private def numeric (t : ScalarType) : Bool := [.int32,.int64,.numeric []].contains t

private def compatible (x y : ScalarType) : Option ScalarType := do
  guard (numeric x && numeric y)
  if x == .numeric [] || y == .numeric [] then return .numeric []
  if x == .int64 || y == .int64 then return .int64
  return .int32

private def polymorphic (n : String) (ts : List ScalarType) : Option Binding := do
  match n,ts with
  | "unnest1",[.array t] | "unnest2",[.array t] =>
    return specialized (scalar n ts t) ["ANYARRAY"] "array-element"
  | "array_to_set",[.array _] =>
    return specialized (signature n ts .record) ["ANYARRAY"] "array-record"
  | "dup",[t] | "duplic",[t] =>
    let (a,b) := if n == "dup" then ("f2","f3") else ("j","k")
    guard (!t.isArray)
    if let some st := t.rangeSubtype? then
      guard (n == "duplic")
      return specialized (fields n ts [(a,st),(b,.array st)] false) ["ANYCOMPATIBLERANGE"] "range-subtype-array"
    guard (numeric t || t == .text)
    return specialized (fields n ts [(a,t),(b,.array t)] false) ["ANYELEMENT"] "element-array"
  | "dup",[a,.array b] =>
    let t ← compatible a b
    return specialized (fields n ts [("f3",t),("f4",.array t)] false)
      ["ANYCOMPATIBLE","ANYCOMPATIBLEARRAY"] "common-array-fields"
  | "anyctest",[a,.array b] =>
    let t ← compatible a b
    return specialized (scalar n ts (.array t) false)
      ["ANYCOMPATIBLE","ANYCOMPATIBLEARRAY"] "common-array"
  | "anyctest",[a,b] =>
    if let some r := b.singleRange? then
      let st ← r.rangeSubtype?
      let key := if b == r then "ANYCOMPATIBLERANGE" else "ANYCOMPATIBLEMULTIRANGE"
      if a == b then return specialized (scalar n ts st false) [key,key] "same-range-subtype"
      guard ((← compatible a st) == st)
      return specialized (scalar n ts b false) ["ANYCOMPATIBLE",key] "same-range"
    let t ← if a == .text && b == .text then some ScalarType.text else compatible a b
    return specialized (scalar n ts t false) ["ANYCOMPATIBLE","ANYCOMPATIBLE"] "common-scalar"
  | "anyctest",[a,.array b,c,d] | "f1",[a,.array b,c,d] | "polyf",[a,.array b,c,d] =>
    guard (a == b && (numeric a || a == .text))
    let t ← compatible c d
    let out := if n == "anyctest" then scalar n ts (.array t) false
      else fields n ts [("x",.array b),("y",.array t)] false
    return specialized out ["ANYELEMENT","ANYARRAY","ANYCOMPATIBLE","ANYCOMPATIBLE"] "element-and-common"
  | "mr_table_succeed",[a,m] =>
    let r ← m.singleRange?
    guard (r != m && r.rangeSubtype? == some a)
    return specialized (fields n ts [("i",a),("r",m)]) ["ANYELEMENT","ANYMULTIRANGE"] "element-multirange"
  | _, [t] =>
    let r ← t.singleRange?
    let st ← r.rangeSubtype?
    let (_,ma) ← stockRanges.find? fun pair => r == .catalogAtom pair.1
    let m := ScalarType.catalogAtom ma
    let (expected,cols) ← match n with
      | "mr_outparam_succeed" => some (m,[("r",m),("t",.text)])
      | "mr_outparam_succeed2" => some (m,[("r",.array st),("t",.text)])
      | "mr_outparam_succeed3" => some (m,[("r",r),("t",.text)])
      | "mr_outparam_succeed4" => some (r,[("r",m),("t",.text)])
      | "mr_inoutparam_succeed" => some (m,[("i",st),("r",m)])
      | "outparam_succeed" => some (r,[("r",r),("t",.text)])
      | "outparam2_succeed" => some (r,[("lu",.array st),("ul",.array st)])
      | "inoutparam_succeed" => some (r,[("i",st),("r",r)])
      | "table_succeed" => some (r,[("l",st),("u",st)])
      | _ => none
    guard (t == expected)
    return specialized (fields n ts cols (n == "table_succeed"))
      [if t == r then "ANYRANGE" else "ANYMULTIRANGE"] "range-family"
  | _,_ => none

private def adapted (n : String) (args : List Advanced.Expr) (types : List ExprType) : Option Binding := do
  let ts := types.map fun t => t.map (·.base.unmodified)
  if n.startsWith "pg_get_wal_" then return ← walCall n args
  if let .literal (.text rel) :: _ := args then
    match n,ts with
    | "skeys",[some ScalarType.text] | "svals",[some ScalarType.text] | "each",[some ScalarType.text] =>
      guard ((TypeProjection.Kind.convert .hstore (.unknown rel)).toOption.isSome)
      let out := if n == "each" then fields n [.text] [("key",.text),("value",.text)]
        else scalar n [.text] .text
      return specialized out ["HSTORE"] "hstore-in"
    | "dfunc",[some ScalarType.text] | "dfunc",[some ScalarType.text,some ScalarType.int32] =>
      let inputs := if args.length == 1 then [ScalarType.text] else [.text,.int32]
      return specialized (fields n inputs [("_a",.varchar []),("_c",.numeric [])] false)
        ["CHARACTER VARYING","NUMERIC"] "varchar-numeric-two-defaults"
    | "dfunc",[some ScalarType.text,some ScalarType.int32,some ScalarType.date] =>
      return specialized (fields n [.text,.int32,.date] [("a",.varchar []),("b",.numeric []),("c",.date)])
        ["CHARACTER VARYING","NUMERIC","DATE"] "varchar-numeric-date-default-last"
    | "anyctest",[some ScalarType.text,some ScalarType.text] => return ← polymorphic n [.text,.text]
    | "bt_page_stats",[some ScalarType.text,some t] | "bt_page_items",[some ScalarType.text,some t] =>
      guard (t == .int32 || t == .int64)
      let b := if n == "bt_page_stats" then
        fields n [.text,t] ([("blkno",.int64),("type",.catalogAtom .internalChar)] ++
          integers ["live_items","dead_items","avg_item_size","page_size","free_size"] ++
          [("btpo_prev",.int64),("btpo_next",.int64),("btpo_level",.int64),("btpo_flags",.int32)]) false
        else fields n [.text,t] [("itemoffset",.smallInt),("ctid",.catalogAtom .tid),("itemlen",.smallInt),
          ("nulls",.bool),("vars",.bool),("data",.text),("dead",.bool),("htid",.catalogAtom .tid),
          ("tids",.array (.catalogAtom .tid))]
      return specialized b ["TEXT","BIGINT"] "block-number"
    | _,[some ScalarType.text] => return ← relationCall n rel []
    | _,[some ScalarType.text,some t] =>
      guard (t == .int32 || t == .int64)
      return ← relationCall n rel [t]
    | _,_ => none
  guard (!args.any (fun | .literal (.text _) => true | _ => false))
  let known ← ts.mapM id
  match n,known with
  | "mki8",[a,b] =>
    guard ([a,b].all (fun t => t == .int32 || t == .int64))
    return specialized (fields n known [("q1",.int64),("q2",.int64)] false)
      ["BIGINT","BIGINT"] "widen-integer"
  | "dfunc",[] =>
    return specialized (fields n [] [("_a",.varchar []),("_c",.numeric [])] false)
      ["CHARACTER VARYING","NUMERIC"] "varchar-numeric-two-defaults"
  | "dfunc",[.int32,.int32] =>
    return specialized (fields n known (integers ["a","b","c","d"])) (List.replicate 4 "INTEGER")
      "four-integers-two-defaults"
  | "pgstatindex",[.name] | "pgstattuple",[.name] =>
    let [f] := RangeProjection.declarations.filter (fun d => d.entry.name == n) | none
    return specialized (signature n known f.entry.result false) ["TEXT"] "name-to-text"
  | _,_ => polymorphic n known

/-- Avoid admitting nested queries with a second, unchecked use of a
specialized binding. Resolution of ordinary variables and aliases is left
to the checked source and projection judgments, including lateral scope. -/
private def plain : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.literal _ | _+1,.null | _+1,.decimal _ | _+1,.column .. | _+1,.countAll => true
  | k+1,.binary _ x y => plain k x && plain k y
  | k+1,.unary _ x | k+1,.cast x _ | k+1,.aggregate _ x _ | k+1,.isNull x _ => plain k x
  | k+1,.array xs | k+1,.call _ xs => xs.all (plain k)
  | _,_ => false

private def resolveCall (e : Advanced.Expr) : Option (Option Binding) := do
  let .call path args := e | none
  guard (args.all (plain 64))
  let n ← match path with
    | [n] | ["public",n] => some n
    | _ => none
  if path == ["generate_series"] then return none
  let matchesName := positional.filter fun b => b.entry.name == n && b.entry.inputs.length == args.length
  if let [b] := matchesName then return some b
  let types ← (checkExprList 1024 [] .empty args).toOption
  return some (← adapted n args types.types)

private def sites : Nat → Advanced.From → Option (List Binding)
  | 0,_ => none
  | _+1,.rangeFunction e .. => do return (← resolveCall e).toList
  | _+1,.functionTable spec calls => do
    guard (!spec.hasModifiers)
    return (← calls.mapM resolveCall).filterMap id
  | _+1,.derived ⟨.values rows,[],false,[],none,none,[],_⟩ .. => do
    guard (rows.all fun row => row.all (plain 64))
    return []
  | k+1,.join _ l r cond => do
    if let .on e := cond then guard (plain 64 e)
    return (← sites k l) ++ (← sites k r)
  | _,_ => none

def elaborate (q : Advanced.Query) : Option (List Binding) := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && q.locking.isEmpty && !q.recursive && !s.distinct && s.distinctOn.isEmpty &&
    (s.whereClause.toList ++ s.having.toList ++ s.groupBy ++ q.orderBy.map (·.expr) ++
     q.limit.toList ++ q.offset.toList).all (plain 64))
  guard (s.items.all fun | .all .. => true | .expression e _ => plain 64 e)
  let calls ← sites 64 (← s.source)
  let unique := calls.eraseDups
  guard (!unique.isEmpty && unique.all fun b => unique.all fun c =>
    b.entry.name != c.entry.name || b == c)
  return unique

def project (bindings : List Binding) : Profile :=
  {tableFunctions := bindings.map Binding.entry}

structure Success (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : decodeCatalogJson src = .ok []
  required : List Binding
  resolved : elaborate q = some required
  analysis : Descriptor.Certificate (project required) [] [] q

def restrict (available required : List Binding) : List Binding :=
  required.filter fun b => decide (b ∈ available)

/-- An environment containing every required action, including the exact
coercion rule and relation dependency, projects to the same query judgment.
Additional declarations unrelated to these resolved sites are immaterial. -/
theorem Success.transfer (c : Success src q) (available : List Binding)
    (realizes : ∀ b ∈ c.required, b ∈ available) :
    Descriptor.Valid (project (restrict available c.required)) [] [] q c.analysis.output := by
  have complete : restrict available c.required = c.required := by
    apply List.filter_eq_self.mpr
    exact fun b hb => decide_eq_true (realizes b hb)
  rw [complete]
  exact c.analysis.valid

theorem Success.excludesMissing (c : Success src q) (available : List Binding)
    (site : b ∈ c.required) (missing : b ∉ available) :
    restrict available c.required ≠ c.required := by
  intro eq
  have h : b ∈ restrict available c.required := eq.symm ▸ site
  exact missing (of_decide_eq_true (List.mem_filter.mp h).2)

private def accept? (src : String) (q : Advanced.Query) : Option (Success src q) := do
  if compact : IndexContract.Lookup.compact src then
    match empty : decodeCatalogJson src with
    | .ok [] =>
      match resolved : elaborate q with
      | some required =>
        let _ ← (RenderContract.inspectQuery q).toOption
        let analysis ← (Descriptor.check (project required) [] [] q 1024).toOption
        return ⟨compact,empty,required,resolved,analysis⟩
      | _ => none
    | _ => none
  none

private def typeName : ScalarType → String
  | .char [] => "bpchar"
  | .catalogAtom .internalChar => "\"char\""
  | .catalogAtom atom => atom.name
  | .array t => typeName t ++ "[]"
  | t => t.dataType.toSql.toLower.replace ", " ","

def Success.columns (c : Success src q) : List Json :=
  c.analysis.output.map fun col =>
    let label := match col.type.base with
      | .int32 => "int32" | .bool => "bool" | t => typeName t
    Json.mkObj [("name",toJson col.name),("type",toJson label),("nullable",toJson col.type.nullable)]

def Success.collations (c : Success src q) :=
  c.analysis.output.map fun col => col.collation.map CollationId.label

private def resultJson : TableFunctionResult → Json
  | .record => Json.mkObj [("kind","record")]
  | .scalar t label => Json.mkObj [("kind","scalar"),("type",toJson t.toSql),("label",toJson label)]
  | .composite cs => Json.mkObj [("kind","composite"),("columns",toJson (cs.map fun col =>
      Json.mkObj [("name",toJson col.name),("type",toJson col.type.base.toSql)]))]

def Binding.json (b : Binding) : Json :=
  Json.mkObj [("schema",toJson b.entry.schema),("name",toJson b.entry.name),
    ("inputs",toJson b.formals),("effectiveInputs",toJson (b.entry.inputs.map DataType.toSql)),
    ("returnsSet",toJson b.many),("result",resultJson b.entry.result),
    ("action",toJson b.action),("relation",toJson b.relation)]

def Success.json (c : Success src q) : Json :=
  Json.mkObj [("kind","select-range-actions"),("status","valid"),
    ("bindings",toJson (c.required.map Binding.json)),("conditions",toJson conditions)]


/-- Candidate constraints precede target-list analysis. A bare RECORD needs
a column definition list even when no projected column names the result. -/
inductive Constraint where
  | equal (left right : ScalarType)
  | nonarray (actual : ScalarType)
  | minimum (arity supplied : Nat)
  | recordColumns (present : Bool)

def Constraint.holds : Constraint → Bool
  | .equal a b => decide (a = b)
  | .nonarray a => !a.isArray
  | .minimum k n => k ≤ n
  | .recordColumns supplied => supplied

def Constraint.sqlstate : Constraint → String
  | .recordColumns _ => "42601"
  | _ => "42883"

def Constraint.reason : Constraint → String
  | .equal .. => "type-identity"
  | .nonarray .. => "nonarray"
  | .minimum .. => "required-arity"
  | .recordColumns .. => "record-definition"

structure Requirement where
  name : Name
  formals : List String
  actual : List ScalarType
  rule : Constraint

/-- A single FROM item has no preceding lateral bindings. Restrict the
failure rules to that position and concrete, independently checked arguments.
No candidate analysis may assume that an unknown string has type TEXT. -/
def requirement (q : Advanced.Query) : Option Requirement := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && q.locking.isEmpty && !q.recursive)
  let some (.rangeFunction (.call path args) _ _ _ _) := s.source | none
  let n ← match path with
    | [n] | ["public",n] => some n
    | _ => none
  guard (args.all (plain 64) && !args.any (fun | .literal (.text _) => true | _ => false))
  let result ← (checkExprList 1024 [] .empty args).toOption
  let ts ← result.types.mapM fun t => t.map (·.base.unmodified)
  match n,ts with
  | "testrngfunc",[] => return ⟨n,[],ts,.recordColumns false⟩
  | "array_to_set",[.array _] => return ⟨n,["ANYARRAY"],ts,.recordColumns false⟩
  | "dfunc",[.int32] => return ⟨n,List.replicate 4 "INTEGER",ts,.minimum 2 ts.length⟩
  | "anyctest",[.array a,.array b] =>
    guard (a == b)
    return ⟨n,List.replicate 2 "ANYCOMPATIBLENONARRAY",ts,.nonarray (.array a)⟩
  | "anyctest",[a,b] =>
    let r ← b.singleRange?
    let subtype ← r.rangeSubtype?
    let family := if b == r then "ANYCOMPATIBLERANGE" else "ANYCOMPATIBLEMULTIRANGE"
    if let some first := a.singleRange? then
      guard ((a == first) == (b == r))
      return ⟨n,[family,family],ts,.equal a b⟩
    let common ← compatible a subtype
    return ⟨n,["ANYCOMPATIBLE",family],ts,.equal common subtype⟩
  | "anyctest",[a,.array b,c,d] | "f1",[a,.array b,c,d] | "polyf",[a,.array b,c,d] =>
    guard (numeric a && numeric b)
    let _ ← compatible c d
    return ⟨n,["ANYELEMENT","ANYARRAY","ANYCOMPATIBLE","ANYCOMPATIBLE"],ts,.equal a b⟩
  | _,_ => none

structure Rejection (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : decodeCatalogJson src = .ok []
  candidate : Requirement
  site : requirement q = some candidate
  impossible : candidate.rule.holds = false

/-- Any analysis using the stipulated single candidate must satisfy its
input and RECORD constraints. A second overload would require new evidence. -/
def Admissible (q : Advanced.Query) : Prop :=
  ∀ c, requirement q = some c → c.rule.holds = true

theorem Rejection.excludes (r : Rejection src q) : ¬ Admissible q := by
  intro ok
  have eq := ok r.candidate r.site
  rw [r.impossible] at eq
  contradiction

inductive Certificate (src : String) (q : Advanced.Query) where
  | accept (checked : Success src q) (compatible : Admissible q)
  | reject (checked : Rejection src q)

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  if let some checked := accept? src q then
    match found : requirement q with
    | none => return .accept checked (by
        intro c eq
        rw [found] at eq
        contradiction)
    | some c =>
      if ok : c.rule.holds = true then return .accept checked (by
        intro candidate eq
        rw [found] at eq
        cases eq
        exact ok)
      none
  if compact : IndexContract.Lookup.compact src then
    match empty : decodeCatalogJson src with
    | .ok [] =>
      let _ ← (RenderContract.inspectQuery q).toOption
      match site : requirement q with
      | some c =>
        if failed : c.rule.holds = false then return .reject ⟨compact,empty,c,site,failed⟩
        none
      | _ => none
    | _ => none
  none

def Certificate.issue : Certificate src q → Option String
  | .accept _ _ => none
  | .reject r => some r.candidate.rule.sqlstate

def Certificate.columns : Certificate src q → List Json
  | .accept c _ => c.columns
  | .reject _ => []

def Certificate.collations : Certificate src q → List (Option String)
  | .accept c _ => c.collations
  | .reject _ => []

private def Constraint.detail : Constraint → Json
  | .equal a b => Json.mkObj [("left",toJson (typeName a)),("right",toJson (typeName b))]
  | .nonarray a => Json.mkObj [("actual",toJson (typeName a))]
  | .minimum k n => Json.mkObj [("minimum",toJson k),("supplied",toJson n)]
  | .recordColumns supplied => Json.mkObj [("definitionPresent",toJson supplied)]

def Certificate.json : Certificate src q → Json
  | .accept c _ => c.json
  | .reject r =>
    let c := r.candidate
    let candidate := Json.mkObj [("schema","public"),("name",toJson c.name),("inputs",toJson c.formals),
      ("actual",toJson (c.actual.map typeName)),("failed",toJson c.rule.reason),("detail",c.rule.detail)]
    Json.mkObj [("kind","select-range-actions"),("status","invalid"),("candidate",candidate),
      ("conditions",toJson conditions)]

end SQLean.SelectContract.RangeActions
