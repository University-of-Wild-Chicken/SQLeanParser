import SQLean.InitialCatalog.Query
import SQLean.SelectContract.CollationChecker

/-! In the bootstrap catalog, the first call in a source-free projection or
at the head of FROM can be resolved after certifying its arguments. Positive
rows are confined to a single complete projection without other clauses.
No routine is invoked, including volatile routines and set-returning calls. -/
namespace SQLean.InitialCatalog.CheckedCalls
open Advanced SelectContract

structure Invocation where
  path : List Name
  args : List Advanced.Expr
  project : Bool
  alias : Option Name

def first? (q : Advanced.Query) : Option Invocation := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty)
  let .select s := q.body | none
  match s.source with
  | some (.rangeFunction (.call path args) ..)
  | some (.functionTable _ (.call path args :: _)) => return ⟨path,args,false,none⟩
  | none =>
    let .expression (.call path args) alias :: rest := s.items | none
    return ⟨path,args,rest.isEmpty && s.whereClause.isNone && s.groupBy.isEmpty &&
      s.having.isNone && !s.distinct && s.distinctOn.isEmpty && q.orderBy.isEmpty &&
      q.limit.isNone && q.offset.isNone,alias⟩
  | _ => none

private def oid := ScalarType.catalogAtom .oid
private def queryType := ScalarType.catalogAtom .tsquery

/-- Unique pg_proc candidates at the given arity, including the omitted
trailing default of parse_ident. The native gate audits the whole candidate
set for each name, including proretset and defaults. -/
def fixed : Name → Nat → Option (List ScalarType × ScalarType)
  | "parse_ident", 1 => some ([.text], .array .text)
  | "parse_ident", 2 => some ([.text,.bool], .array .text)
  | "regexp_matches", 2 => some ([.text,.text], .array .text)
  | "regexp_matches", 3 => some ([.text,.text,.text], .array .text)
  | "pg_get_object_address", 3 => some ([.text,.array .text,.array .text], .catalogAtom .anonymousRecord)
  | "json_object", 1 => some ([.array .text], .json)
  | "json_object", 2 => some ([.array .text,.array .text], .json)
  | "json_strip_nulls", 1 => some ([.json], .json)
  | "json_to_tsvector", 2 => some ([.json,.jsonb], .catalogAtom .tsvector)
  | "json_to_tsvector", 3 => some ([.catalogAtom .regconfig,.json,.jsonb], .catalogAtom .tsvector)
  | "ts_rewrite", 2 => some ([queryType,.text], queryType)
  | "ts_rewrite", 3 => some ([queryType,queryType,queryType], queryType)
  | "currtid2", 2 => some ([.text,.catalogAtom .tid], .catalogAtom .tid)
  | "set_config", 3 => some ([.text,.text,.bool], .text)
  | "lo_create", 1 => some ([oid], oid)
  | "lo_get", 1 => some ([oid], .bytea)
  | "lo_get", 3 => some ([oid,.int64,.int32], .bytea)
  | "lo_unlink", 1 => some ([oid], .int32)
  | "lo_open", 2 => some ([oid,.int32], .int32)
  | "lo_from_bytea", 2 => some ([oid,.bytea], oid)
  | "factorial", 1 => some ([.int64], .numeric [])
  | "make_time", 3 => some ([.int32,.int32,.doublePrecision], .time [])
  | "make_timestamp", 6 => some ([.int32,.int32,.int32,.int32,.int32,.doublePrecision], .timestamp [])
  | "pg_replication_origin_create", 1 => some ([.text], oid)
  | "pg_get_function_arg_default", 2 => some ([oid,.int32], .text)
  | "pg_stat_have_stats", 3 => some ([.text,oid,oid], .bool)
  | "pg_read_file", 1 => some ([.text], .text)
  | "pg_read_file", 2 => some ([.text,.bool], .text)
  | "pg_read_file", 3 => some ([.text,.int64,.int64], .text)
  | "pg_read_file", 4 => some ([.text,.int64,.int64,.bool], .text)
  | "pg_read_binary_file", 1 => some ([.text], .bytea)
  | "pg_read_binary_file", 2 => some ([.text,.bool], .bytea)
  | "pg_read_binary_file", 3 => some ([.text,.int64,.int64], .bytea)
  | "pg_read_binary_file", 4 => some ([.text,.int64,.int64,.bool], .bytea)
  | "pg_ls_dir", 1 => some ([.text], .text)
  | "pg_ls_dir", 3 => some ([.text,.bool,.bool], .text)
  | "lo_import", 1 => some ([.text], oid)
  | "lo_import", 2 => some ([.text,oid], oid)
  | "lo_export", 2 => some ([oid,.text], .int32)
  | "lo_truncate", 2 => some ([.int32,.int32], .int32)
  | "lo_truncate64", 2 => some ([.int32,.int64], .int32)
  | "lo_lseek", 3 => some ([.int32,.int32,.int32], .int32)
  | "lo_lseek64", 3 => some ([.int32,.int64,.int32], .int64)
  | "lo_tell", 1 => some ([.int32], .int32)
  | "lo_tell64", 1 => some ([.int32], .int64)
  | "lowrite", 2 => some ([.int32,.bytea], .int32)
  | "loread", 2 => some ([.int32,.int32], .bytea)
  | "sha224", 1 | "sha256", 1 | "sha384", 1 | "sha512", 1 => some ([.bytea], .bytea)
  | "xmlcomment", 1 => some ([.text], .catalogAtom .xml)
  | "query_to_xml", 4 => some ([.text,.bool,.bool,.text], .catalogAtom .xml)
  | "xpath", 2 => some ([.text,.catalogAtom .xml], .array (.catalogAtom .xml))
  | "xpath", 3 => some ([.text,.catalogAtom .xml,.array .text], .array (.catalogAtom .xml))
  | _, _ => none

private def implicitInput (source target : ScalarType) : Bool :=
  source == target || match source, target with
    | .smallInt, .int32 | .smallInt, .int64 | .int32, .int64
    | .smallInt, .numeric [] | .int32, .numeric [] | .int64, .numeric []
    | .smallInt, .doublePrecision | .int32, .doublePrecision | .int64, .doublePrecision
    | .real, .doublePrecision | .numeric [], .doublePrecision
    | .smallInt, .catalogAtom .oid | .int32, .catalogAtom .oid | .int64, .catalogAtom .oid => true
    | _, _ => false

private def fits (e : Advanced.Expr) (input : ScalarInput) (target : ScalarType) : Bool :=
  match input, e with
  | .unknown _, .null => true
  | .unknown _, .literal (.text value) =>
    match target with
    | .catalogAtom .xml => value.utf8ByteSize < 256 && simpleXmlDocument value
    | .catalogAtom .tid => tidLiteral value
    | _ => LiteralInput.classify target value == .accepted
  | .known t, _ => implicitInput t.base.unmodified target
  | _, _ => false

/-- In privilege-function families, an unknown chooses the sole string
category candidate over oid. Integral inputs have only the oid candidate. -/
private def privilege (n : Name) (args : List ScalarInput) : Option (List ScalarType × ScalarType) := do
  guard (["has_function_privilege", "has_parameter_privilege", "has_table_privilege",
    "has_schema_privilege", "has_sequence_privilege", "has_foreign_data_wrapper_privilege",
    "has_server_privilege", "has_type_privilege"].contains n)
  let object := fun (a : ScalarInput) =>
    if n == "has_parameter_privilege" || a.base.isNone || a.base == some .text then ScalarType.text else oid
  match args with
  | [a,b,_] =>
    let user := if a.base.isNone || a.base == some .name then ScalarType.name else oid
    return ([user, object b, .text], .bool)
  | [b,_] => return ([object b, .text], .bool)
  | _ => none

/-- A concrete first array fixes the polymorphic element. For the compatible
family we require the other polymorphic inputs to match or be unknown. -/
private def arrays (n : Name) (args : List ScalarInput) : Option (List ScalarType × ScalarType) := do
  let a :: rest := args | none
  let some (.array elem) := a.base.map ScalarType.unmodified | none
  let array := ScalarType.array elem
  let same := fun (x : ScalarInput) => x.base.all (·.unmodified == elem)
  match n, rest with
  | "array_dims", [] => return ([array], .text)
  | "cardinality", [] | "array_ndims", [] => return ([array], .int32)
  | "array_to_json", [] => return ([array], .json)
  | "array_to_json", [_] => return ([array,.bool], .json)
  | "array_sample", [_] | "trim_array", [_] => return ([array,.int32], array)
  | "array_position", [x] => guard (same x); return ([array,elem], .int32)
  | "array_position", [x,_] => guard (same x); return ([array,elem,.int32], .int32)
  | "array_positions", [x] => guard (same x); return ([array,elem], .array .int32)
  | "array_remove", [x] => guard (same x); return ([array,elem], array)
  | "array_replace", [x,y] => guard (same x && same y); return ([array,elem,elem], array)
  | "array_cat", [_] => return ([array,array], array)
  | _, _ => none

/-- The two numeric overloads of width_bucket have the same count input.
An exact numeric operand wins over preferred float8 unless a float argument
eliminates the numeric candidate. For polymorphic width_bucket we require
an already-known element type to avoid guessing a common supertype. -/
private def specialized (name : Name) (args : List ScalarInput) :
    Option (List ScalarType × ScalarType) := do
  match name, args with
  | "width_bucket", [a,b,c,_] =>
    let observed := [a,b,c].filterMap fun x => x.base.map ScalarType.unmodified
    let target := if observed.contains (.numeric []) &&
        !observed.contains .real && !observed.contains .doublePrecision then
      ScalarType.numeric [] else .doublePrecision
    return ([target,target,target,.int32], .int32)
  | "width_bucket", [a,b] =>
    let element ← a.base.map ScalarType.unmodified
    guard (!element.isArray && b.base.all (·.unmodified == .array element))
    return ([element,.array element], .int32)
  | "to_json", [a] | "to_jsonb", [a] =>
    let element ← a.base.map ScalarType.unmodified
    return ([element], if name == "to_json" then .json else .jsonb)
  | _, _ => none

abbrev Decision := Except QueryLookup.Error (List OutputColumn)

def resolve (app : Invocation) (types : List ExprType) (cs : List CollationDerivation) :
    Option Decision := do
  if let some error := QueryLookup.callFailure app.path app.args false then
    return .error error
  guard (app.project && app.alias.all TableNamespace.idOK)
  guard (cs.all fun c => c == .none || c == .implicit .databaseDefault || c == .implicit .c)
  let n ← builtinName app.path
  let inputs := scalarInputs app.args types
  let (targets,result) ← fixed n inputs.length <|> privilege n inputs <|> arrays n inputs <|> specialized n inputs
  guard (app.args.length == inputs.length && inputs.length == targets.length)
  guard (((app.args.zip inputs).zip targets).all fun ((e, input), target) => fits e input target)
  guard (!result.collatable || cs.all (· != .implicit .c))
  let label := outputName (.call app.path app.args) app.alias
  return .ok [⟨label,⟨result,true⟩,result.defaultCollation⟩]

structure Certificate (q : Advanced.Query) where
  app : Invocation
  first : first? q = some app
  typed : ExprListCertificate [] .empty app.args
  collations : CollationListCertificate .basicV37 [] .empty app.args
  aligned : collations.types = typed.types
  result : Decision
  verified : resolve app typed.types collations.derivations = some result

def check? (q : Advanced.Query) : Option (Certificate q) := do
  match h : first? q with
  | none => none
  | some app =>
    let typed ← (checkExprList 256 [] .empty app.args).toOption
    let cs ← (checkCollationList 256 .basicV37 [] .empty app.args).toOption
    if same : cs.types = typed.types then
      match selected : resolve app typed.types cs.derivations with
      | none => none
      | some result => return ⟨app,h,typed,cs,same,result,selected⟩
    else none

def decide? (q : Advanced.Query) : Option Decision := (check? q).map (·.result)

end SQLean.InitialCatalog.CheckedCalls
