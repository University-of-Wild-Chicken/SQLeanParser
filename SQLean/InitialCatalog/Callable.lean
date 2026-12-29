import SQLean.InitialCatalog.Query
import SQLean.CallableDefinitionContract.Spec

/-! CREATE AGGREGATE and CREATE OPERATOR on a fresh cluster.
Only names whose full pg_catalog overload inventory is projected, or which
are independently known to be absent, participate in closed lookup.
New object numbers denote allocation slots. They are relative to this
one definition, never assumed to be actual OIDs in a running database. -/
namespace SQLean.InitialCatalog.Callable
open Advanced CallableDefinitionContract

def conditions := [
  "Unmodified PostgreSQL 16.15 database postgres, superuser sqlean_test, empty public schema, stock support functions and default privileges.",
  "Fresh object OIDs starting at 16384 denote symbolic slots in allocation order. pg_temp is the logical name of the current backend's newly allocated schema."]

-- BEGIN stock inventory
private def types : List Ty := [
    ⟨16,"pg_catalog","bool","b",true,true,true,true,some 1000,false,1,true,"c"⟩,
    ⟨17,"pg_catalog","bytea","b",true,true,true,true,some 1001,false,-1,false,"i"⟩,
    ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
    ⟨21,"pg_catalog","int2","b",true,true,true,true,some 1005,false,2,true,"s"⟩,
    ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
    ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
    ⟨26,"pg_catalog","oid","b",true,true,true,true,some 1028,false,4,true,"i"⟩,
    ⟨600,"pg_catalog","point","b",true,true,true,true,some 1017,false,16,false,"d"⟩,
    ⟨602,"pg_catalog","path","b",true,true,true,true,some 1019,false,-1,false,"d"⟩,
    ⟨603,"pg_catalog","box","b",true,true,true,true,some 1020,false,32,false,"d"⟩,
    ⟨604,"pg_catalog","polygon","b",true,true,true,true,some 1027,false,-1,false,"d"⟩,
    ⟨700,"pg_catalog","float4","b",true,true,true,true,some 1021,false,4,true,"i"⟩,
    ⟨701,"pg_catalog","float8","b",true,true,true,true,some 1022,false,8,true,"d"⟩,
    ⟨1000,"pg_catalog","_bool","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1001,"pg_catalog","_bytea","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1005,"pg_catalog","_int2","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1009,"pg_catalog","_text","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1016,"pg_catalog","_int8","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1017,"pg_catalog","_point","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1019,"pg_catalog","_path","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1020,"pg_catalog","_box","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1021,"pg_catalog","_float4","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1022,"pg_catalog","_float8","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1027,"pg_catalog","_polygon","b",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨1028,"pg_catalog","_oid","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1231,"pg_catalog","_numeric","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1263,"pg_catalog","_cstring","b",true,true,true,true,none,true,-1,false,"i"⟩,
    ⟨1700,"pg_catalog","numeric","b",true,true,true,true,some 1231,false,-1,false,"i"⟩,
    ⟨2249,"pg_catalog","record","p",true,true,true,true,some 2287,false,-1,false,"d"⟩,
    ⟨2275,"pg_catalog","cstring","p",true,true,true,true,some 1263,false,-2,false,"c"⟩,
    ⟨2276,"pg_catalog","any","p",true,true,true,true,none,false,4,true,"i"⟩,
    ⟨2277,"pg_catalog","anyarray","p",true,true,true,true,none,false,-1,false,"d"⟩,
    ⟨2281,"pg_catalog","internal","p",true,true,true,true,none,false,8,true,"d"⟩,
    ⟨2283,"pg_catalog","anyelement","p",true,true,true,true,none,false,4,true,"i"⟩,
    ⟨2287,"pg_catalog","_record","p",true,true,true,true,none,true,-1,false,"d"⟩,
    ⟨5077,"pg_catalog","anycompatible","p",true,true,true,true,none,false,4,true,"i"⟩,
    ⟨5078,"pg_catalog","anycompatiblearray","p",true,true,true,true,none,false,-1,false,"d"⟩]

private def supports : List Proc := [
    ⟨65,"pg_catalog","int4eq",[23, 23],16,"f",false,"i",true,true,true⟩,
    ⟨66,"pg_catalog","int4lt",[23, 23],16,"f",false,"i",true,true,true⟩,
    ⟨101,"pg_catalog","eqsel",[2281, 26, 2281, 23],701,"f",false,"s",true,true,true⟩,
    ⟨105,"pg_catalog","eqjoinsel",[2281, 26, 2281, 21, 2281],701,"f",false,"s",true,true,true⟩,
    ⟨144,"pg_catalog","int4ne",[23, 23],16,"f",false,"i",true,true,true⟩,
    ⟨147,"pg_catalog","int4gt",[23, 23],16,"f",false,"i",true,true,true⟩,
    ⟨177,"pg_catalog","int4pl",[23, 23],23,"f",false,"i",true,true,true⟩,
    ⟨181,"pg_catalog","int4mi",[23, 23],23,"f",false,"i",true,true,true⟩,
    ⟨212,"pg_catalog","int4um",[23],23,"f",false,"i",true,true,true⟩,
    ⟨213,"pg_catalog","int2um",[21],21,"f",false,"i",true,true,true⟩,
    ⟨218,"pg_catalog","float8pl",[701, 701],701,"f",false,"i",true,true,true⟩,
    ⟨219,"pg_catalog","float8mi",[701, 701],701,"f",false,"i",true,true,true⟩,
    ⟨378,"pg_catalog","array_append",[5078, 5077],5078,"f",false,"i",true,true,true⟩,
    ⟨467,"pg_catalog","int8eq",[20, 20],16,"f",false,"i",true,true,true⟩,
    ⟨468,"pg_catalog","int8ne",[20, 20],16,"f",false,"i",true,true,true⟩,
    ⟨469,"pg_catalog","int8lt",[20, 20],16,"f",false,"i",true,true,true⟩,
    ⟨470,"pg_catalog","int8gt",[20, 20],16,"f",false,"i",true,true,true⟩,
    ⟨515,"pg_catalog","array_larger",[2277, 2277],2277,"f",false,"i",true,true,true⟩,
    ⟨768,"pg_catalog","int4larger",[23, 23],23,"f",false,"i",true,true,true⟩,
    ⟨973,"pg_catalog","path_inter",[602, 602],16,"f",false,"i",true,true,true⟩,
    ⟨1219,"pg_catalog","int8inc",[20],20,"f",false,"i",true,true,true⟩,
    ⟨1376,"pg_catalog","factorial",[20],1700,"f",false,"i",true,true,true⟩,
    ⟨1428,"pg_catalog","poly_contain_pt",[604, 600],16,"f",false,"i",true,true,true⟩,
    ⟨1702,"pg_catalog","numeric_out",[1700],2275,"f",false,"i",true,true,true⟩,
    ⟨1724,"pg_catalog","numeric_add",[1700, 1700],1700,"f",false,"i",true,true,true⟩,
    ⟨1837,"pg_catalog","numeric_avg",[2281],1700,"f",false,"i",true,true,true⟩,
    ⟨1840,"pg_catalog","int2_sum",[20, 21],20,"f",false,"i",true,true,true⟩,
    ⟨1841,"pg_catalog","int4_sum",[20, 23],20,"f",false,"i",true,true,true⟩,
    ⟨1906,"pg_catalog","int8xor",[20, 20],20,"f",false,"i",true,true,true⟩,
    ⟨1963,"pg_catalog","int4_avg_accum",[1016, 23],1016,"f",false,"i",true,true,true⟩,
    ⟨1964,"pg_catalog","int8_avg",[1016],1700,"f",false,"i",true,true,true⟩,
    ⟨2740,"pg_catalog","numeric_avg_serialize",[2281],17,"f",false,"i",true,true,true⟩,
    ⟨2741,"pg_catalog","numeric_avg_deserialize",[17, 2281],2281,"f",false,"i",true,true,true⟩,
    ⟨2804,"pg_catalog","int8inc_any",[20, 2276],20,"f",false,"i",true,true,true⟩,
    ⟨2858,"pg_catalog","numeric_avg_accum",[2281, 1700],2281,"f",false,"i",true,true,true⟩,
    ⟨3337,"pg_catalog","numeric_avg_combine",[2281, 2281],2281,"f",false,"i",true,true,true⟩,
    ⟨3970,"pg_catalog","ordered_set_transition",[2281, 2276],2281,"f",false,"i",true,true,true⟩,
    ⟨3971,"pg_catalog","ordered_set_transition_multi",[2281, 2276],2281,"f",false,"i",true,true,true⟩,
    ⟨3973,"pg_catalog","percentile_disc_final",[2281, 701, 2283],2283,"f",false,"i",true,true,true⟩,
    ⟨3987,"pg_catalog","rank_final",[2281, 2276],20,"f",false,"i",true,true,true⟩]

private def strictFunctions : List Nat := [65, 66, 101, 105, 144, 147, 177, 181, 212, 213, 218, 219, 467, 468, 469, 470, 515, 768, 973, 1219, 1376, 1428, 1702, 1724, 1906, 1963, 1964, 2740, 2741, 2804]

private def variadics : List (Nat × Nat) := [(3971,2276), (3987,2276)]

private def operatorNames : List Name :=
  ["!!", "!~", "!~*", "!~~", "!~~*", "#", "##", "#-", "#>", "#>>", "%", "&",
    "&&", "&<", "&<|", "&>", "*", "*<", "*<=", "*<>", "*=", "*>", "*>=", "+",
    "-", "->", "->>", "-|-", "/", "<", "<->", "<<", "<<=", "<<|", "<=", "<>",
    "<@", "<^", "=", ">", ">=", ">>", ">>=", ">^", "?", "?#", "?&", "?-",
    "?-|", "?|", "?||", "@", "@-@", "@>", "@?", "@@", "@@@", "^", "^@", "|",
    "|&>", "|/", "|>>", "||", "||/", "~", "~*", "~<=~", "~<~", "~=", "~>=~", "~>~",
    "~~", "~~*"]
-- END stock inventory

def stockOperator (name : Name) : Bool := operatorNames.contains name

def initial : State :=
  let catalog : ConversionContract.State :=
    {superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := schemas
     closedTypes := types.map (·.name), closedFunctions := supports.map (·.name)
     types, functions := supports, languages := [], casts := [], transforms := []}
  {objects := ⟨catalog,schemas,[],[],[],none⟩, database := "postgres", schemas, createSchemas := schemas
   creationSchema := some "public", strictFunctions, variadicFunctions := variadics
   binaryCoercions := [], freshOids := [16384,16385,16386], stockRoutineAcl := true, aggregateRows := []}

private def safeSchema (n : Name) :=
  n == "pg_catalog" || n == "public" || (ConversionContract.nameOk n && unknownSchema n)

/-- Existing int2/int4/int8 prefix operators. The pg_operator key
includes namespace, symbol and both input OIDs. A prefix operator uses
zero for its absent left operand. -/
private def unaryInteger (name : Name) (right : Nat) : Option OperatorObjectContract.Row := do
  let entries ← match right with
    | 20 => some [("@",473,1230),("-",484,462),("~",1889,1907),("+",1916,1910)]
    | 21 => some [("@",682,1253),("-",559,213),("~",1877,1895),("+",1917,1911)]
    | 23 => some [("@",773,1251),("-",558,212),("~",1883,1901),("+",1918,1912)]
    | _ => none
  let (_,oid,impl) ← entries.find? (fun row => row.1 == name)
  return {emptyOp oid "pg_catalog" name 0 right with
    implementation := impl, result := right, protectedObject := true}

/-- The extra types serve operand lookup even for missing implementations.
A successful definition also requires a complete implementation signature. -/
private def leftOperands : List Ty := [
    ⟨790,"pg_catalog","money","b",true,true,true,true,some 791,false,8,true,"d"⟩,
    ⟨1114,"pg_catalog","timestamp","b",true,true,true,true,some 1115,false,8,true,"d"⟩,
    ⟨1184,"pg_catalog","timestamptz","b",true,true,true,true,some 1185,false,8,true,"d"⟩,
    ⟨3614,"pg_catalog","tsvector","b",true,true,true,true,some 3643,false,-1,false,"i"⟩,
    ⟨3615,"pg_catalog","tsquery","b",true,true,true,true,some 3645,false,-1,false,"i"⟩]

/-- Every pg_catalog overload of the binary Boolean procedures whose two
arguments are taken from leftOperands. Includes both directions of mixed
timestamp and text-search comparisons. All these procedures are strict. -/
private def booleanOperators : List Proc := [
    ⟨888,"pg_catalog","cash_eq",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨889,"pg_catalog","cash_ne",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨890,"pg_catalog","cash_lt",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨891,"pg_catalog","cash_le",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨892,"pg_catalog","cash_gt",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨893,"pg_catalog","cash_ge",[790, 790],16,"f",false,"i",true,true,true⟩,
    ⟨1152,"pg_catalog","timestamptz_eq",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨1153,"pg_catalog","timestamptz_ne",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨1154,"pg_catalog","timestamptz_lt",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨1155,"pg_catalog","timestamptz_le",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨1156,"pg_catalog","timestamptz_ge",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨1157,"pg_catalog","timestamptz_gt",[1184, 1184],16,"f",false,"i",true,true,true⟩,
    ⟨2052,"pg_catalog","timestamp_eq",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2053,"pg_catalog","timestamp_ne",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2054,"pg_catalog","timestamp_lt",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2055,"pg_catalog","timestamp_le",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2056,"pg_catalog","timestamp_ge",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2057,"pg_catalog","timestamp_gt",[1114, 1114],16,"f",false,"i",true,true,true⟩,
    ⟨2520,"pg_catalog","timestamp_lt_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2521,"pg_catalog","timestamp_le_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2522,"pg_catalog","timestamp_eq_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2523,"pg_catalog","timestamp_gt_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2524,"pg_catalog","timestamp_ge_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2525,"pg_catalog","timestamp_ne_timestamptz",[1114, 1184],16,"f",false,"s",true,true,true⟩,
    ⟨2527,"pg_catalog","timestamptz_lt_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨2528,"pg_catalog","timestamptz_le_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨2529,"pg_catalog","timestamptz_eq_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨2530,"pg_catalog","timestamptz_gt_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨2531,"pg_catalog","timestamptz_ge_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨2532,"pg_catalog","timestamptz_ne_timestamp",[1184, 1114],16,"f",false,"s",true,true,true⟩,
    ⟨3616,"pg_catalog","tsvector_lt",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3617,"pg_catalog","tsvector_le",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3618,"pg_catalog","tsvector_eq",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3619,"pg_catalog","tsvector_ne",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3620,"pg_catalog","tsvector_ge",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3621,"pg_catalog","tsvector_gt",[3614, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3634,"pg_catalog","ts_match_vq",[3614, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3635,"pg_catalog","ts_match_qv",[3615, 3614],16,"f",false,"i",true,true,true⟩,
    ⟨3662,"pg_catalog","tsquery_lt",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3663,"pg_catalog","tsquery_le",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3664,"pg_catalog","tsquery_eq",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3665,"pg_catalog","tsquery_ne",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3666,"pg_catalog","tsquery_ge",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3667,"pg_catalog","tsquery_gt",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3691,"pg_catalog","tsq_mcontains",[3615, 3615],16,"f",false,"i",true,true,true⟩,
    ⟨3692,"pg_catalog","tsq_mcontained",[3615, 3615],16,"f",false,"i",true,true,true⟩]

private def withOperatorSupport (s : State) (functions : List Name) : State := Id.run do
  let added := booleanOperators.filter (fun p => functions.contains p.name)
  if added.isEmpty then return s
  let c := s.objects.catalog
  let catalog := {c with types := leftOperands ++ c.types
                         closedTypes := (leftOperands.map (·.name) ++ c.closedTypes).eraseDups
                         functions := added ++ c.functions
                         closedFunctions := (added.map (·.name) ++ c.closedFunctions).eraseDups}
  return {s with objects := {s.objects with catalog}
                 strictFunctions := added.map (·.oid) ++ s.strictFunctions}

/-- Grant closed-world information only for referenced names. All other
stock names that lack an overload projection stay open. -/
private def projection (obj : OpMemberRef) (args : List RoutineTargetArg)
    (opts : List DefinitionOption) (isOp : Bool) (unaryCatalog := false) : Result State := do
  covered (obj.schema.all fun ns => ns == "public" || unknownSchema ns || (isOp && ns == "pg_temp") ||
    (unaryCatalog && isOp && ns == "pg_catalog"))
    "creation in a stock schema"
  let tmp := obj.schema == some "pg_temp"
  let spaces := schemas ++ if tmp then ["pg_temp"] else []
  let mut typeNames := []
  let mut functions := if isOp then [] else [obj.name]
  let mut operators := if isOp then [obj.name] else []
  for a in args do
    let r ← dataName initial a.type
    covered (r.schema.all safeSchema) "non-default input type schema"
    typeNames := r.name :: typeNames
  for o in opts do
    if ["stype","stype1","basetype","mstype","leftarg","rightarg"].contains o.name then
      if let .ok r := refOption initial o then
        covered (r.schema.all safeSchema) "non-default data type schema"
        typeNames := r.name :: typeNames
    if ["function","procedure","sfunc","sfunc1","finalfunc","combinefunc","msfunc","minvfunc",
        "serialfunc","deserialfunc","restrict","join"].contains o.name then
      if let .ok r := refOption initial o then
        covered (r.schema.all safeSchema) "non-default support function schema"
        functions := r.name :: functions
    if isOp && ["negator","commutator"].contains o.name then
      let r ← refOption initial o
      covered (!tmp && r.schema.all (fun ns => ns == "public" || (unknownSchema ns && ConversionContract.nameOk ns)))
        "non-public operator links"
      operators := r.name :: operators
  let absent := typeNames.filter fun n => !catalogNames.contains n
  let missing := functions.filter fun n => !routineNames.contains n
  let c := initial.objects.catalog
  let catalog := {c with closedTypes := (c.closedTypes ++ absent).eraseDups
                         closedFunctions := (c.closedFunctions ++ missing).eraseDups}
  let mut state := {initial with
    schemas := spaces, createSchemas := spaces
    objects := {initial.objects with catalog, closedOperators := operators.eraseDups}}
  if isOp then
    state := withOperatorSupport state functions
    let _ ← creation state obj
    if unaryCatalog then
      -- Compare the exact unary key, not all overloads of its symbol.
      let operands ← operandProperties state opts
      covered (operands.left == 0 && [20,21,23].contains operands.right &&
        opts.all (fun o => ["rightarg","function","procedure"].contains o.name))
        "integer unary catalog signature"
      if let some old := unaryInteger obj.name operands.right then
        state := {state with objects := {state.objects with operators := [old]}}
    for o in opts do
      if ["commutator","negator"].contains o.name then
        let r ← refOption state o
        if r.schema.isNone && operatorNames.contains r.name then
          let operands ← operandProperties state opts
          covered (r.name == "##" && operands.left == 602 && operands.right == 602) "stock operator link"
  covered (legal state) "initial callable inventory"
  return state

structure Output where
  after : State
  /-- Serialization and moving-aggregate support OIDs, in pg_aggregate order. -/
  extra : List Nat

private def support (s : State) (opt : DefinitionOption) (args : List Nat) (result : Nat) : Result Nat := do
  let r ← refOption s opt
  let p ← visibleFn s r args
  need (p.result == result) "42804"
  return p.oid

/-- Turn a polymorphic support signature into the types at this call.
The stored catalog continues to record the original pg_proc signature.
A sole incompatible overload cannot be selected by implicit conversion
from int4 to int2 or internal to int4 on this installation. -/
private def effective (s : State) (sig : Signature) (st : Ty)
    (opts : List DefinitionOption) : Result State := do
  let mut fs := s.objects.catalog.functions
  let inputs := sig.types.map (·.oid)
  for o in opts do
    if ["sfunc","combinefunc","finalfunc"].contains o.name then
      let r ← refOption s o
      if r.schema.all (· == "pg_catalog") then
        if o.name == "sfunc" && sig.variadic == 0 then
          if st.oid == 2281 && inputs.drop sig.directCount == [2283] then
            fs := fs.map fun p => if p.oid == 3970 && r.name == p.name then {p with args := [2281,2283]} else p
          if st.oid == 1022 && inputs == [701] && sig.kind == "n" then
            fs := fs.map fun p => if p.oid == 378 && r.name == p.name then {p with args := [1022,701], result := 1022} else p
        if o.name == "finalfunc" && st.oid == 23 && sig.kind == "n" && (get opts "finalfunc_extra").isNone then
          fs := fs.filter fun p => p.oid != 213 || p.name != r.name
        if o.name == "combinefunc" && st.oid == 2281 then
          fs := fs.filter fun p => p.oid != 768 || p.name != r.name
  return {s with objects := {s.objects with catalog := {s.objects.catalog with functions := fs}}}

private def restore (s : State) : State :=
  let catalog := s.objects.catalog
  let fs := supports ++ catalog.functions.filter (·.oid ≥ 16384)
  {s with objects := {s.objects with catalog := {catalog with functions := fs}}}

private def aggregateOutput (s : State) (replace : Bool) (r : OpMemberRef) (decl : AggregateDeclaration)
    (opts : List DefinitionOption) : Result Output := do
  let _ ← creation s r
  let serial := get opts "serialfunc"
  let deserial := get opts "deserialfunc"
  let moving := get opts "mstype"
  let keys := ["serialfunc","deserialfunc","mstype","msfunc","minvfunc","minitcond"]
  let core := opts.filter fun o => !keys.contains o.name
  covered ((opts.map (·.name)).Nodup && !(moving.isSome && serial.isSome)) "mixed support settings"
  let (_,sig,st,normalized) ← aggregateArgs s r decl core
  let s ← effective s sig st normalized
  if core.length == opts.length then return ⟨restore (← aggregate s replace r decl opts),[]⟩
  covered (sig.kind == "n" && sig.variadic == 0) "ordinary aggregate"
  let mut extra := []
  if serial.isSome || deserial.isSome then
    covered (opts.all fun o => ["sfunc","stype","finalfunc","combinefunc","finalfunc_modify","serialfunc",
      "deserialfunc"].contains o.name) "other serialization options"
  if moving.isSome then
    let some state := moving | throw (.outside "moving state")
    let some mf := get opts "msfunc" | throw (.outside "moving transition")
    let some inv := get opts "minvfunc" | throw (.outside "moving inverse")
    covered (serial.isNone && deserial.isNone && (get opts "combinefunc").isNone)
      "mixed moving and combine declarations"
    let mt ← typeOption s state
    covered (mt.oid == st.oid && mt.kind != "p" && (get opts "finalfunc").isNone)
      "identical moving state and result"
    if let some v ← optText opts "minitcond" then initValue mt v
    let after ← aggregate s replace r decl core
    let args := mt.oid :: sig.types.map (·.oid)
    let f ← support s mf args mt.oid
    let i ← support s inv args mt.oid
    covered (s.strictFunctions.contains f == s.strictFunctions.contains i &&
      (!s.strictFunctions.contains f || (get opts "minitcond").isSome || sig.types.head?.any (·.oid == mt.oid)))
      "moving strictness"
    covered ((get opts "minitcond").isNone) "moving initial value projection"
    return ⟨restore after,[0,0,mt.oid,f,i]⟩
  covered (serial.isSome || deserial.isSome) "moving declaration"
  covered (st.oid == 2281 && sig.types.map (·.oid) == [1700]) "serialized internal numeric state"
  need (serial.isSome == deserial.isSome) "42P13"
  let some trans := get normalized "sfunc" | throw (.outside "transition function")
  let t ← support s trans [2281,1700] 2281
  covered (t == 2858 && (get opts "initcond").isNone) "numeric accumulator"
  if let (some a, some b) := (serial,deserial) then
    let x ← support s a [2281] 17
    let y ← support s b [17,2281] 2281
    extra := [x,y,0,0,0]
  let after ← aggregate s replace r decl core
  return ⟨restore after,extra⟩

/-- A single row is an appropriate projection when adding a signature in
pg_catalog or referencing an existing negator with its own prior backlink.
The generic successor contract requires reciprocal links. PostgreSQL
retains a nonzero backlink, so the new link need not be reciprocal. -/
def projectedOperator (cmd : CallableDefinition) : Option OperatorObjectContract.Row := do
  let .operator path opts := cmd | none
  let .ok r := names initial path | none
  guard ((opts.map (·.name)).Nodup && ConversionContract.nameOk r.name)
  if r.schema == some "pg_catalog" then
    guard (opts.length == 2)
    let .ok s := projection r [] opts true true | none
    let .ok after := operator s r opts | none
    let [row] := after.objects.operators | none
    return row
  guard (r.schema.all (· == "public") && opts.length == 4)
  let some neg := get opts "negator" | none
  let .ok n := refOption initial neg | none
  guard (n.schema.all (· == "pg_catalog") && r.name != n.name)
  let plain := opts.filter (·.name != "negator")
  let .ok s := projection r [] plain true | none
  let .ok after := operator s r plain | none
  let [row] := after.objects.operators | none
  guard (row.left == row.right && row.result == 16)
  let operators ← match row.left with
    | 20 => some [("=",410),("<>",411),("<",412),(">",413),("<=",414),(">=",415)]
    | 21 => some [("=",94),("<>",519),("<",95),(">",520),("<=",522),(">=",524)]
    | 23 => some [("=",96),("<>",518),("<",97),(">",521),("<=",523),(">=",525)]
    | _ => none
  let other ← operators.lookup n.name
  return {row with negator := other}

def projected? (cmd : CallableDefinition) :
    Option {row // projectedOperator cmd = some row} :=
  match projectedOperator cmd with
  | some row => some ⟨row,rfl⟩
  | none => none

/-- Every stock overload of sum has one input and no variadic expansion.
Ordinary non-nullary aggregates require at least two inputs to the
transition function, independently of implicit argument coercions. A
nullary declaration with an exact state-type match still fails because
lookup_agg_function requires an ordinary function. -/
private def checkTransitionArity (s : State) (r : OpMemberRef) (decl : AggregateDeclaration)
    (opts : List DefinitionOption) : Result Unit := do
  unless opts.length == 2 && (get opts "stype").isSome do return
  let some o := get opts "sfunc" | return
  unless o.value == some (.name ["sum"]) || o.value == some (.name ["pg_catalog","sum"]) do return
  let .arguments args none := decl | return
  unless args.length < 100 && args.all (·.mode == .unspecified) do return
  let (_,sig,st,_) ← aggregateArgs s r decl opts
  if sig.kind == "n" && st.kind == "b" && sig.types.all (·.kind == "b") &&
      (!sig.types.isEmpty || [20,21,23,700,701,790,1186,1700].contains st.oid) then
    throw (.sql "42883")

/-- These rows are needed only to resolve operands before looking up
the procedure. They make no claim about other operators on these types. -/
private def distanceOperands : List Ty := [
    ⟨1082,"pg_catalog","date","b",true,true,true,true,some 1182,false,4,true,"i"⟩,
    ⟨1083,"pg_catalog","time","b",true,true,true,true,some 1183,false,8,true,"d"⟩,
    ⟨1186,"pg_catalog","interval","b",true,true,true,true,some 1187,false,16,false,"d"⟩]

private def simpleOperatorOption (o : DefinitionOption) : Bool :=
  match o.name,o.value with
  | "leftarg",some (.name [n]) | "rightarg",some (.name [n])
  | "procedure",some (.name [n]) | "function",some (.name [n])
  | "restrict",some (.name [n]) | "join",some (.name [n]) => ConversionContract.nameOk n
  | "leftarg",some (.keyword k) | "rightarg",some (.keyword k) =>
    ["text","time","timestamp","interval","int","integer","smallint","bigint","real"].contains k
  | "commutator",some (.operator [n]) | "commutator",some (.string n) => validOperator n
  | _,_ => false

structure OperandFailure (obj : OpMemberRef) (opts : List DefinitionOption) where
  snapshot : State
  coherent : legal snapshot = true
  code : String
  early : code = "42704" ∨ code = "42883"
  rejected : operator snapshot obj opts = .error (.sql code)

theorem OperandFailure.noSuccess {obj opts} (bad : OperandFailure obj opts) (after : State) :
    operator bad.snapshot obj opts ≠ .ok after := by
  simp [bad.rejected]

/-- DefineOperator resolves both operand types, then LookupFuncName on
the implementation, then the estimators and commutator. If lookup must
fail before the links are visited, an incomplete inventory of matching
stock operator symbols cannot obscure the earlier failure. -/
private def absentImplementation? (obj : OpMemberRef) (opts : List DefinitionOption) :
    Option (OperandFailure obj opts) := do
  guard (obj.schema.all (· == "public") && validOperator obj.name &&
    (opts.map (·.name)).Nodup && opts.all simpleOperatorOption)
  let [support] := opts.filter fun o => ["procedure","function"].contains o.name | none
  let some (.name [fn]) := support.value | none
  guard (!routineNames.contains fn && !fn.startsWith "_pg_")
  let left ← (refOption initial (← get opts "leftarg")).toOption
  let right ← (refOption initial (← get opts "rightarg")).toOption
  let known := (distanceOperands ++ leftOperands ++ types).map (·.name)
  guard (known.contains left.name && (known.contains right.name || !catalogNames.contains right.name))
  let c := initial.objects.catalog
  let extra := if catalogNames.contains right.name then [] else [right.name]
  let catalog := {c with types := distanceOperands ++ leftOperands ++ c.types
                         closedTypes := (extra ++ known ++ c.closedTypes).eraseDups
                         closedFunctions := fn :: c.closedFunctions}
  let s := {initial with objects := {initial.objects with catalog}}
  if coherent : legal s = true then
    match fail : operator s obj opts with
    | .error (.sql "42704") => return ⟨s,coherent,"42704",.inl rfl,fail⟩
    | .error (.sql "42883") => return ⟨s,coherent,"42883",.inr rfl,fail⟩
    | _ => none
  else none

/-- A well-formed SORTOP name does not need to resolve until after the
input signature. Keep successful signatures subject to the full checker. -/
private def simpleSorted (opts : List DefinitionOption) : Bool :=
  (opts.map (·.name)).Nodup && ["sortop","sfunc","stype"].all (fun k => (get opts k).isSome) &&
    opts.all fun o => match o.name,o.value with
    | "sortop",some (.operator [op]) => validOperator op
    | "sfunc",some (.name [n]) | "stype",some (.name [n])
    | "combinefunc",some (.name [n]) => ConversionContract.nameOk n
    | "parallel",some (.name [n]) => ["safe","restricted","unsafe"].contains n
    | _,_ => false

def evaluate (cmd : CallableDefinition) : Result Output := do
  let result ← match cmd with
    | .operator path opts => do
      let r ← names initial path
      if let some bad := absentImplementation? r opts then throw (.sql bad.code)
      let stockKey := r.schema == some "pg_catalog" && ["+","-","@","~"].contains r.name &&
        opts.length == 2 && (opts.map (·.name)).Nodup
      let s ← projection r [] opts true stockKey
      let after ← operator s r opts
      pure (Output.mk after [])
    | .aggregate replace path decl opts => do
      let r ← names initial path
      let args := match decl with
        | .legacy => []
        | .arguments direct ordered => direct ++ ordered.getD []
      let s ← projection r args opts false
      if simpleSorted opts && (decl matches .arguments [_] none) then
        let _ ← creation s r
        let _ ← signature s decl opts
      checkTransitionArity s r decl opts
      aggregateOutput s replace r decl opts
  covered (legal result.after) "consistent successor catalog"
  return result

inductive Decision (cmd : CallableDefinition) where
  | accept (row : Output) (proof : evaluate cmd = .ok row)
  | reject (code : String) (proof : evaluate cmd = .error (.sql code))

def decide? (cmd : CallableDefinition) : Option (Decision cmd) :=
  match h : evaluate cmd with
  | .ok row => some (.accept row h)
  | .error (.sql code) => some (.reject code h)
  | .error (.outside _) => none

theorem rejection_excludes_success {cmd : CallableDefinition} {code : String}
    (h : evaluate cmd = .error (.sql code)) (out : Output) : evaluate cmd ≠ .ok out := by
  simp [h]

end SQLean.InitialCatalog.Callable
