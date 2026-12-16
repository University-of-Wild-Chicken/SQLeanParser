import SQLean.InitialCatalog.Query
import SQLean.OpFamilyContract.Spec

/-! Initial operator families and classes. PostgreSQL resolves the access method
before searching for the object, but a creation destination before the method.
A missing family rules out ALTER without requiring any member signatures.
The stock tables below contain the complete pg_catalog key sets, independently
checked by scripts/check_initial_operators_cli.py. -/
namespace SQLean.InitialCatalog.Operators
open Advanced OpFamilyContract

def conditions := ["Fresh PostgreSQL 16.15 database postgres, bootstrap user sqlean_test, default search path, empty public schema and no event triggers.",
  "The index access methods, operator classes, families, exact operator signatures and visible routines and types are stock."]

def methods : List Name := ["brin","btree","gin","gist","hash","spgist"]

def families : Name → List Name
  | "brin" =>
    ["bit_minmax_ops", "box_inclusion_ops", "bpchar_bloom_ops", "bpchar_minmax_ops",
     "bytea_bloom_ops", "bytea_minmax_ops", "char_bloom_ops", "char_minmax_ops",
     "datetime_bloom_ops", "datetime_minmax_multi_ops", "datetime_minmax_ops", "float_bloom_ops",
     "float_minmax_multi_ops", "float_minmax_ops", "integer_bloom_ops", "integer_minmax_multi_ops",
     "integer_minmax_ops", "interval_bloom_ops", "interval_minmax_multi_ops", "interval_minmax_ops",
     "macaddr8_bloom_ops", "macaddr8_minmax_multi_ops", "macaddr8_minmax_ops", "macaddr_bloom_ops",
     "macaddr_minmax_multi_ops", "macaddr_minmax_ops", "name_bloom_ops", "name_minmax_ops",
     "network_bloom_ops", "network_inclusion_ops", "network_minmax_multi_ops", "network_minmax_ops",
     "numeric_bloom_ops", "numeric_minmax_multi_ops", "numeric_minmax_ops", "oid_bloom_ops",
     "oid_minmax_multi_ops", "oid_minmax_ops", "pg_lsn_bloom_ops", "pg_lsn_minmax_multi_ops",
     "pg_lsn_minmax_ops", "range_inclusion_ops", "text_bloom_ops", "text_minmax_ops",
     "tid_bloom_ops", "tid_minmax_multi_ops", "tid_minmax_ops", "time_bloom_ops",
     "time_minmax_multi_ops", "time_minmax_ops", "timetz_bloom_ops", "timetz_minmax_multi_ops",
     "timetz_minmax_ops", "uuid_bloom_ops", "uuid_minmax_multi_ops", "uuid_minmax_ops",
     "varbit_minmax_ops"]
  | "btree" =>
    ["array_ops", "bit_ops", "bool_ops", "bpchar_ops",
     "bpchar_pattern_ops", "bytea_ops", "char_ops", "datetime_ops",
     "enum_ops", "float_ops", "integer_ops", "interval_ops",
     "jsonb_ops", "macaddr8_ops", "macaddr_ops", "money_ops",
     "multirange_ops", "network_ops", "numeric_ops", "oid_ops",
     "oidvector_ops", "pg_lsn_ops", "range_ops", "record_image_ops",
     "record_ops", "text_ops", "text_pattern_ops", "tid_ops",
     "time_ops", "timetz_ops", "tsquery_ops", "tsvector_ops",
     "uuid_ops", "varbit_ops", "xid8_ops"]
  | "gin" =>
    ["array_ops", "jsonb_ops", "jsonb_path_ops", "tsvector_ops"]
  | "gist" =>
    ["box_ops", "circle_ops", "multirange_ops", "network_ops",
     "point_ops", "poly_ops", "range_ops", "tsquery_ops",
     "tsvector_ops"]
  | "hash" =>
    ["aclitem_ops", "array_ops", "bool_ops", "bpchar_ops",
     "bpchar_pattern_ops", "bytea_ops", "char_ops", "cid_ops",
     "date_ops", "enum_ops", "float_ops", "integer_ops",
     "interval_ops", "jsonb_ops", "macaddr8_ops", "macaddr_ops",
     "multirange_ops", "network_ops", "numeric_ops", "oid_ops",
     "oidvector_ops", "pg_lsn_ops", "range_ops", "record_ops",
     "text_ops", "text_pattern_ops", "tid_ops", "time_ops",
     "timestamp_ops", "timestamptz_ops", "timetz_ops", "uuid_ops",
     "xid8_ops", "xid_ops"]
  | "spgist" =>
    ["box_ops", "kd_point_ops", "network_ops", "poly_ops",
     "quad_point_ops", "range_ops", "text_ops"]
  | _ => []

def classes : Name → List Name
  | "brin" =>
    ["bit_minmax_ops", "box_inclusion_ops", "bpchar_bloom_ops", "bpchar_minmax_ops",
     "bytea_bloom_ops", "bytea_minmax_ops", "char_bloom_ops", "char_minmax_ops",
     "date_bloom_ops", "date_minmax_multi_ops", "date_minmax_ops", "float4_bloom_ops",
     "float4_minmax_multi_ops", "float4_minmax_ops", "float8_bloom_ops", "float8_minmax_multi_ops",
     "float8_minmax_ops", "inet_bloom_ops", "inet_inclusion_ops", "inet_minmax_multi_ops",
     "inet_minmax_ops", "int2_bloom_ops", "int2_minmax_multi_ops", "int2_minmax_ops",
     "int4_bloom_ops", "int4_minmax_multi_ops", "int4_minmax_ops", "int8_bloom_ops",
     "int8_minmax_multi_ops", "int8_minmax_ops", "interval_bloom_ops", "interval_minmax_multi_ops",
     "interval_minmax_ops", "macaddr8_bloom_ops", "macaddr8_minmax_multi_ops", "macaddr8_minmax_ops",
     "macaddr_bloom_ops", "macaddr_minmax_multi_ops", "macaddr_minmax_ops", "name_bloom_ops",
     "name_minmax_ops", "numeric_bloom_ops", "numeric_minmax_multi_ops", "numeric_minmax_ops",
     "oid_bloom_ops", "oid_minmax_multi_ops", "oid_minmax_ops", "pg_lsn_bloom_ops",
     "pg_lsn_minmax_multi_ops", "pg_lsn_minmax_ops", "range_inclusion_ops", "text_bloom_ops",
     "text_minmax_ops", "tid_bloom_ops", "tid_minmax_multi_ops", "tid_minmax_ops",
     "time_bloom_ops", "time_minmax_multi_ops", "time_minmax_ops", "timestamp_bloom_ops",
     "timestamp_minmax_multi_ops", "timestamp_minmax_ops", "timestamptz_bloom_ops", "timestamptz_minmax_multi_ops",
     "timestamptz_minmax_ops", "timetz_bloom_ops", "timetz_minmax_multi_ops", "timetz_minmax_ops",
     "uuid_bloom_ops", "uuid_minmax_multi_ops", "uuid_minmax_ops", "varbit_minmax_ops"]
  | "btree" =>
    ["array_ops", "bit_ops", "bool_ops", "bpchar_ops",
     "bpchar_pattern_ops", "bytea_ops", "char_ops", "cidr_ops",
     "date_ops", "enum_ops", "float4_ops", "float8_ops",
     "inet_ops", "int2_ops", "int4_ops", "int8_ops",
     "interval_ops", "jsonb_ops", "macaddr8_ops", "macaddr_ops",
     "money_ops", "multirange_ops", "name_ops", "numeric_ops",
     "oid_ops", "oidvector_ops", "pg_lsn_ops", "range_ops",
     "record_image_ops", "record_ops", "text_ops", "text_pattern_ops",
     "tid_ops", "time_ops", "timestamp_ops", "timestamptz_ops",
     "timetz_ops", "tsquery_ops", "tsvector_ops", "uuid_ops",
     "varbit_ops", "varchar_ops", "varchar_pattern_ops", "xid8_ops"]
  | "gin" =>
    ["array_ops", "jsonb_ops", "jsonb_path_ops", "tsvector_ops"]
  | "gist" =>
    ["box_ops", "circle_ops", "inet_ops", "multirange_ops",
     "point_ops", "poly_ops", "range_ops", "tsquery_ops",
     "tsvector_ops"]
  | "hash" =>
    ["aclitem_ops", "array_ops", "bool_ops", "bpchar_ops",
     "bpchar_pattern_ops", "bytea_ops", "char_ops", "cid_ops",
     "cidr_ops", "date_ops", "enum_ops", "float4_ops",
     "float8_ops", "inet_ops", "int2_ops", "int4_ops",
     "int8_ops", "interval_ops", "jsonb_ops", "macaddr8_ops",
     "macaddr_ops", "multirange_ops", "name_ops", "numeric_ops",
     "oid_ops", "oidvector_ops", "pg_lsn_ops", "range_ops",
     "record_ops", "text_ops", "text_pattern_ops", "tid_ops",
     "time_ops", "timestamp_ops", "timestamptz_ops", "timetz_ops",
     "uuid_ops", "varchar_ops", "varchar_pattern_ops", "xid8_ops",
     "xid_ops"]
  | "spgist" =>
    ["box_ops", "inet_ops", "kd_point_ops", "poly_ops",
     "quad_point_ops", "range_ops", "text_ops"]
  | _ => []

/-- The complete binary (int4,int4) operator name projection. -/
def integerOperators : List Name :=
  ["#","%","&","*","+","-","/","<","<<","<=","<>","=",">",">=",">>","|"]

/-- Such a key exists only in pg_catalog. A qualified public object cannot
be satisfied by a homonymous system family or class. -/
def present (isClass : Bool) (method : Name) (obj : OpMemberRef) : Bool :=
  obj.schema.all (· == "pg_catalog") &&
    (if isClass then classes method else families method).contains obj.name

private def admissible (ref : OpMemberRef) : Bool :=
  TableNamespace.idOK ref.name && ref.schema.all fun ns =>
    TableNamespace.idOK ns && (schemas.contains ns || unknownSchema ns)

private def typeOids : List (Name × Nat) :=
  [("int2",21),("int4",23),("int8",20),("text",25),("macaddr",829),("uuid",2950)]

private def lookupType (t : DataType) : Option (Except String Nat) := do
  guard (t.modifiers.isEmpty && !t.name.isArray)
  let n := SelectContract.typeNameLabel t.name
  if let .named ns _ := t.name then
    guard (admissible ⟨ns,n⟩)
    if ns.any unknownSchema then return .error "3F000"
    guard (ns.all fun s => s == "pg_catalog" || s == "public")
    if ns == some "public" || !catalogNames.contains n then return .error "42704"
  return .ok (← typeOids.lookup n)

private def typeList (ts : List DataType) : Option (Except String (List Nat)) := do
  let mut oids := []
  for t in ts do
    match ← lookupType t with
    | .error code => return .error code
    | .ok oid => oids := oid :: oids
  return .ok oids.reverse

/-- Only pass over a search item once its two operand types, strategy and
stock boolean operator are resolved. Do not cross a duplicate strategy. -/
private def memberFailure (method : Name) (input : Option Nat)
    (items : List (OpFamilyItem DataType)) : Option String := do
  guard (supportedMethod method)
  let mut seen := []
  for item in items do
    match item with
    | .search n op args =>
      guard (methodSlot method false n && !seen.contains n && pinnedName op)
      let ts ← match args with
        | some ts => do guard (ts.length == 2); typeList ts
        | none => input.map (fun oid => .ok [oid,oid])
      match ts with
      | .error code => return code
      | .ok [a,b] =>
        -- The backend scanner rewrites != to the catalog spelling <>.
        let symbol := if op.name == "!=" then "<>" else op.name
        if a == 23 && b == 23 && TableNamespace.idOK symbol &&
            !integerOperators.contains symbol then return "42883"
        guard (input == some a && a == b)
        let slot := if method == "hash" then 2 else n-1
        guard (["<","<=","=",">=",">"][slot]? == some symbol &&
          ((stockOperators a b)[slot]?.isSome || (a == 25 && slot == 2)))
        seen := n :: seen
      | _ => none
    | .support n none fn args =>
      guard (methodSlot method true n && args.length ≤ 100)
      match ← typeList args with
      | .error code => return code
      | .ok _ =>
        guard (admissible fn && pinnedName fn && !routineNames.contains fn.name)
        return "42883"
    | _ => none
  none

/-- Storage-only classes implicitly create an empty family of the same
name. Equal storage and input types are stored as InvalidOid in opckeytype. -/
structure Output where
  schema : Option Name
  name : Name
  method : Name
  isClass : Bool
  skipped : Bool
  owner : Option Name
  input : Option Nat
  storage : Option Nat
  deriving Repr, BEq, DecidableEq

private def dropOutcome (obj : OpMemberRef) (m : Name) (cls guarded : Bool) : Option (Except String Output) :=
  if present cls m obj then none
  else if guarded then some (.ok ⟨obj.schema,obj.name,m,cls,true,none,none,none⟩)
  else some (.error (if obj.schema.any unknownSchema then "3F000" else "42704"))

theorem drop_success_is_guarded_absence {obj : OpMemberRef} {m : Name} {cls guarded : Bool} {row : Output}
    (h : dropOutcome obj m cls guarded = some (.ok row)) :
    guarded = true ∧ present cls m obj = false ∧ row.skipped = true := by
  unfold dropOutcome at h
  split at h
  · contradiction
  · rename_i absent
    split at h
    · rename_i guardTrue
      cases h
      exact ⟨guardTrue, Bool.eq_false_iff.mpr absent, rfl⟩
    · cases h

def evaluate (cmd : Cmd) : Option (Except String Output) := do
  let obj := cmd.object
  let m := cmd.method
  guard (admissible obj && TableNamespace.idOK m)
  let creating := (cmd.action matches .createFamily | .createClass ..)
  if creating then
    if obj.schema.any unknownSchema then return .error "3F000"
    guard (obj.schema.all (· == "public"))
  if m == "heap" then return .error "55000"
  if !methods.contains m then return .error "42704"
  match cmd.action with
  | .drop cls guarded _ => dropOutcome obj m cls guarded
  | .add _ | .remove _ =>
    if obj.schema.any unknownSchema then return .error "3F000"
    if !present false m obj then return .error "42704"
    let .add [item] := cmd.action | none
    return .error (← memberFailure m none [item])
  | .createFamily => return .ok ⟨some "public",obj.name,m,false,false,some "sqlean_test",none,none⟩
  | .createClass d t family items =>
    let input ← lookupType t
    match input with
    | .error code => return .error code
    | .ok oid =>
      if let some f := family then
        guard (admissible f)
        if f.schema.any unknownSchema then return .error "3F000"
        if !present false m f then return .error "42704"
        none
      guard (supportedMethod m)
      if let [.storage other] := items then
        match ← lookupType other with
        | .error code => return .error code
        | .ok target =>
          if target != oid then return .error "42P17"
          -- Every projected input has a stock default for both methods.
          if d then return .error "42710"
          return .ok ⟨some "public",obj.name,m,true,false,some "sqlean_test",some oid,some 0⟩
      return .error (← memberFailure m (some oid) items)

end SQLean.InitialCatalog.Operators
