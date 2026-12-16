import SQLean.InitialCatalog.Query
import SQLean.InitialCatalog.Collations
import SQLean.StructuredTypeContract.Checker

/-! Instantiate the type-transition certificates on the public creation schema.
Fresh OIDs are local binders. Report the names and links they induce instead
of assuming that a particular physical OID is next in the server sequence. -/
namespace SQLean.InitialCatalog.TypeCreation
open Advanced

inductive Created where
  | shell (name : Name) (input output : Nat)
  | range (name arrayName multi multiArray : Name) (subtype opclass : Nat)
      (collation : Option Name) (difference : Nat) (constructors : List Name)
  | composite (name arrayName : Name) (attributes : List StructuredTypeContract.Attribute)
  deriving BEq, Repr

private def types : List BaseTypeContract.TypeRow :=
  [builtin 21 "int2", builtin 23 "int4", builtin 20 "int8" "d", builtin 700 "float4",
   builtin 701 "float8" "d", builtin 790 "money" "d", builtin 1082 "date",
   builtin 1700 "numeric", {builtin 25 "text" with collation := 100},
   {builtin 1007 "_int4" with element := 23, category := "A"}]
where
  builtin (oid : Nat) (name : Name) (alignment := "i") : BaseTypeContract.TypeRow :=
    {oid, name, alignment, schema := "pg_catalog", owner := "sqlean_test"}

private def path := ["pg_catalog","public"]

private def catalog (names : List Name) : BaseTypeContract.State :=
  { database := "postgres", actor := "sqlean_test", superuser := true, owned := []
    namespaces := [⟨"pg_catalog",11,true,true⟩,⟨"public",2200,true,false⟩]
    creationSchema := some "public", searchPath := path, closedTypes := names ++ types.map (·.name)
    closedRoutines := names ++ ["float8mi","float4mi"], descendants := []
    freshOids := [16384,16385,16386,16387], types
    routines := [⟨219,"pg_catalog","float8mi",[701,701],701,"f"⟩,
                 ⟨205,"pg_catalog","float4mi",[700,700],700,"f"⟩]
    pinnedRoutines := [219,205], pinnedTypes := types.map (·.oid) }

private def collations : List CollationVersionContract.Row :=
  [row 100 "default" "d", row 950 "C" "c", row 951 "POSIX" "c",
   row 12387 "en_US" "c" (some "UTF8"), row 12542 "en-x-icu" "i"]
where
  row (i : Nat) (n provider : Name) (enc := none) : CollationVersionContract.Row :=
    ⟨i,"pg_catalog",n,"sqlean_test",enc,provider,none,none,false⟩

/-- Only the range/composite transition receives the additional type
metadata. In the string category, varchar is binary-coercible to both
text and bpchar. The preferred text type decides the default opclass. -/
private def structuredTypes : List BaseTypeContract.TypeRow :=
  [{oid := 1043, name := "varchar", schema := "pg_catalog", owner := "sqlean_test",
    collation := 100, category := "S"},
   {oid := 114, name := "json", schema := "pg_catalog", owner := "sqlean_test"},
   {oid := 1083, name := "time", schema := "pg_catalog", owner := "sqlean_test",
    alignment := "d", category := "D"},
   {oid := 1114, name := "timestamp", schema := "pg_catalog", owner := "sqlean_test",
    alignment := "d", category := "D"},
   {oid := 1184, name := "timestamptz", schema := "pg_catalog", owner := "sqlean_test",
    alignment := "d", category := "D", preferred := true}] ++
  types.map fun t => if t.oid == 25 then {t with category := "S", preferred := true} else t

/-- PostgreSQL 16.15 btree pg_opclass rows, including nondefault entries.
The regression gate checks the complete (OID, name, input, default) snapshot. -/
private def btreeClasses : List StructuredTypeContract.Opclass :=
  [cls 10000 "array" 2277, cls 10002 "bit" 1560, cls 10003 "bool" 16,
   cls 10004 "bpchar" 1042, cls 4219 "bpchar_pattern" 1042 false, cls 10006 "bytea" 17,
   cls 10007 "char" 18, cls 10009 "cidr" 869 false, cls 3122 "date" 1082,
   cls 10069 "enum" 3500, cls 10012 "float4" 700, cls 3123 "float8" 701,
   cls 10015 "inet" 869, cls 1979 "int2" 21, cls 1978 "int4" 23,
   cls 3124 "int8" 20, cls 10022 "interval" 1186, cls 10088 "jsonb" 3802,
   cls 10026 "macaddr8" 774, cls 10024 "macaddr" 829, cls 10047 "money" 790,
   cls 10080 "multirange" 4537, cls 10028 "name" 19, cls 3125 "numeric" 1700,
   cls 1981 "oid" 26, cls 10032 "oidvector" 30, cls 10067 "pg_lsn" 3220,
   cls 10076 "range" 3831, cls 10036 "record_image" 2249 false, cls 10034 "record" 2249,
   cls 3126 "text" 25, cls 4217 "text_pattern" 25 false, cls 10050 "tid" 27,
   cls 10038 "time" 1083, cls 3128 "timestamp" 1114, cls 3127 "timestamptz" 1184,
   cls 10041 "timetz" 1266, cls 10074 "tsquery" 3615, cls 10071 "tsvector" 3614,
   cls 10065 "uuid" 2950, cls 10043 "varbit" 1562, cls 10044 "varchar" 25 false,
   cls 4218 "varchar_pattern" 25 false, cls 10053 "xid8" 5069]
where
  cls (oid : Nat) (stem : Name) (input : Nat) (defaultClass := true) : StructuredTypeContract.Opclass :=
    ⟨oid,"pg_catalog",stem ++ "_ops",input,defaultClass⟩

private def structured (names columns closed : List Name) : StructuredTypeContract.State :=
  let catalog := catalog names
  let catalog := {catalog with
    closedRoutines := "int4eq" :: "lseg_eq" :: catalog.closedRoutines
    pinnedRoutines := 65 :: 999 :: catalog.pinnedRoutines
    routines := ⟨65,"pg_catalog","int4eq",[23,23],16,"f"⟩ ::
      ⟨999,"pg_catalog","lseg_eq",[601,601],16,"f"⟩ :: catalog.routines}
  let typeOids := structuredTypes.map (·.oid)
  let knownTypes := names ++ structuredTypes.map (·.name)
  { catalog := {catalog with types := structuredTypes, pinnedTypes := typeOids, closedTypes := knownTypes}
    collations := ⟨"postgres","UTF8",true,[],path,path,path,collations⟩
    createSchemas := ["public"], closedCollations := closed ++ collations.map (·.name)
    typeUsage := typeOids, closedOpclassTypes := typeOids
    classes := btreeClasses
    -- Binary coercions from this subject-type inventory to btree inputs.
    binaryCoercions := [(1007,2277),(23,26),(25,1042),(1043,25),(1043,1042)], executable := [205,219,65,999], immutable := [205,219,65,999]
    ranges := [], constructors := [], casts := [], composites := []
    closedRelations := columns, existingRelations := [], freshObjects := [16388,16389,16390,16391,16392,16393] }

private def publicTarget : List Name → Option Name
  | [n] | ["public",n] => do
    guard (TableNamespace.idOK n && !catalogNames.contains n)
    return n
  | _ => none

private def rejected : SelectContract.Failure → Option (Except String Created)
  | .invalid d => do
    guard (d.code.startsWith "postgresql.")
    return .error (d.code.drop 11).toString
  | _ => none

def base (c : BaseTypeDDL) : Option (Except String Created) := do
  let n ← publicTarget c.target
  match BaseTypeContract.check (some (catalog [n])) c with
  | .error e => rejected e
  | .ok cert =>
    guard (c.edit == .shell)
    let t ← cert.after.types.find? (·.schema == "public")
    return .ok (.shell t.name t.input t.output)

-- PostgreSQL resolves an undecorated int4[] to pg_catalog._int4 before
-- consulting the default btree opclass for anyarray.
private def normalize (o : DefinitionOption) : Option DefinitionOption := do
  if let some (.typed (.named t)) := o.value then
    guard (o.name == "subtype" && !t.setOf && t.base.modifiers.isEmpty)
    if t.bounds.isEmpty && !t.arrayKeyword && t.base.name == .varchar then
      return {o with value := some (.name ["pg_catalog","varchar"])}
    guard (t.bounds == [none] && t.base.name == .named none "int4")
    return {o with value := some (.name ["pg_catalog","_int4"])}
  guard (o.value.any (· matches .name _ | .keyword _))
  return o

private def rangeState (n : Name) (opts : List DefinitionOption) : Option StructuredTypeContract.State := do
  let mut closed := []
  let mut absentFunctions := []
  let mut names := [n,"_" ++ n]
  let mut multi ← (StructuredTypeContract.multiName n).toOption
  for o in opts do
    let parts ← (BaseTypeContract.qnames o).toOption
    guard (parts.all TableNamespace.idOK)
    match o.name,parts with
    | "subtype",[t] | "subtype",["pg_catalog",t] =>
      if !catalogNames.contains t then names := t :: names
      else guard (structuredTypes.any (·.name == t))
    | "multirange_type_name",[t] | "multirange_type_name",["public",t] => multi := t
    | "multirange_type_name",["pg_catalog","int4"] => multi := "int4"
    | "multirange_type_name",[ns,t] => guard (unknownSchema ns); multi := t
    | "subtype_diff",[f] | "subtype_diff",["pg_catalog",f] =>
      if !routineNames.contains f then absentFunctions := f :: absentFunctions
      else guard (["float8mi","float4mi","lseg_eq","int4eq"].contains f)
    | "canonical",[_] | "canonical",["pg_catalog",_] =>
      -- A fresh public target has no shell. PostgreSQL diagnoses this
      -- before looking up the canonical function.
      pure ()
    | "subtype_opclass",[_] => pure ()
    | "subtype_opclass",[schema,_] =>
      guard (path.contains schema || unknownSchema schema)
    -- A missing support-function namespace has different lookup semantics
    -- from a missing operator-class namespace. Keep that path outside.
    | "subtype_diff",["public",k] => absentFunctions := k :: absentFunctions
    | "collation",[k] | "collation",["pg_catalog",k] =>
      if !collationNames.contains k then closed := k :: closed
      else guard (collations.any (·.name == k))
    | _,_ => none
  let s := structured (multi :: ("_" ++ multi) :: names) [] closed
  return {s with catalog := {s.catalog with closedRoutines := absentFunctions ++ s.catalog.closedRoutines}}

/-- Composite attributes retain their written modifiers through the
structured-type checker. Only pin a complete collation lookup when the
initial catalog supplies its row or excludes the name. -/
private def compositeState (n : Name) (fields : List CompositeAttributeDefinition) :
    Option StructuredTypeContract.State := do
  let mut closed := []
  for f in fields do
    guard (TableNamespace.idOK f.name)
    let t ← match f.type with
      | .named t | .modified t _ [] => some t
      | _ => none
    let (ns,base) ← ConversionContract.typeName t.base.name
    guard (ns.all (· == "pg_catalog") && structuredTypes.any (·.name == base))
    if let some p := f.collation then
      guard (p.all TableNamespace.idOK)
      match p with
      | [k] | ["pg_catalog",k] =>
        if !collationNames.contains k then closed := k :: closed
        else guard (collations.any (·.name == k))
      | [space,k] =>
        guard (space == "public" || unknownSchema space)
        closed := k :: closed
      | _ => none
  return structured [n,"_" ++ n] [n] closed

private def rangeInput (ns : List Name) (opts : List DefinitionOption) :
    Option (StructuredTypeContract.State × StructuredTypeDDL) := do
  let n ← publicTarget ns
  let options ← opts.mapM normalize
  return (← rangeState n options, StructuredTypeDDL.range ns options)

/-- In a fresh backend pg_temp does not yet resolve. A valid scalar
attribute reaches its collation lookup before the heap is created. -/
private def unallocatedCollation (ns : List Name) (f : CompositeAttributeDefinition) : Option String := do
  let n ← publicTarget ns
  let some [space,key] := f.collation | none
  guard (space == "pg_temp" || space == "information_schema")
  guard (TableNamespace.idOK key)
  let bare := {f with collation := none}
  let s ← compositeState n [bare]
  let _ ← (StructuredTypeContract.resolveAttribute s bare).toOption
  -- information_schema exists but contains no collations.
  return if space == "pg_temp" then "3F000" else "42704"

/-- findRangeSubtypeDiffFunction uses missing_ok for the support routine,
then reports an absent signature even if its schema did not exist. Check
that subtype lookup and the default btree class have succeeded first. -/
private def absentDifference (ns : List Name) (opts : List DefinitionOption) : Option String := do
  let ([sub],[diff]) := opts.partition (·.name == "subtype") | none
  guard (diff.name == "subtype_diff" && diff.value.any (· matches .name _))
  let [space,key] ← (BaseTypeContract.qnames diff).toOption | none
  guard ((unknownSchema space || space == "pg_temp") && [space,key].all TableNamespace.idOK)
  let n ← publicTarget ns
  let opt ← normalize sub
  let s ← rangeState n [opt]
  let ty ← (StructuredTypeContract.typeArg s opt).toOption
  guard (ty.kind != "p" && s.typeUsage.contains ty.oid)
  let _ ← (StructuredTypeContract.opclass s ty none).toOption
  return "42883"

def check (c : StructuredTypeDDL) : Option (Except String Created) := do
  if let .range ns opts := c then
    if let some code := absentDifference ns opts then return .error code
  if let .composite ns [f] := c then
    if let some code := unallocatedCollation ns f then return .error code
  let (s,cmd) ← match c with
    | .range ns opts => do
      match ns with
      | [schema,n] =>
        if unknownSchema schema then
          guard (TableNamespace.idOK schema && TableNamespace.idOK n)
          pure (structured [n] [] [], c)
        else rangeInput ns opts
      | _ => rangeInput ns opts
    | .alterComposite [n] _ => do
      guard ((QueryLookup.relation none n).isSome)
      pure (structured [] [n] [],c)
    | .composite ["pg_catalog",n] fields => do
      guard (TableNamespace.idOK n && TableNamespace.idOK ("_" ++ n) && !relationNames.contains n &&
        !catalogNames.contains n && !catalogNames.contains ("_" ++ n))
      pure (← compositeState n fields,c)
    | .composite ns fields => do
      let n ← publicTarget ns
      pure (← compositeState n fields,c)
    | _ => none
  match StructuredTypeContract.check (some s) cmd with
  | .error e => rejected e
  | .ok cert =>
    -- Even the bootstrap superuser cannot create an ordinary composite
    -- relation in pg_catalog with allow_system_table_mods disabled.
    if c matches .composite ["pg_catalog",_] _ then return .error "42501"
    let after := cert.after
    let find := fun id => after.catalog.types.find? (·.oid == id)
    if let [row] := after.composites then
      let t ← find row.type
      let a ← find t.arrayOid
      return .ok (.composite t.name a.name row.attributes)
    let [r] := after.ranges | none
    let t ← find r.oid
    let m ← find r.multi
    let a ← find t.arrayOid
    let b ← find m.arrayOid
    let coll := (collations.find? (·.oid == r.collation)).map (·.name)
    return .ok (.range t.name a.name m.name b.name r.subtype r.opclass coll r.difference
      (after.constructors.map (·.source)))

end SQLean.InitialCatalog.TypeCreation
