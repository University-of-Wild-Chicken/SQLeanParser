import SQLean.PostgresGrammar.TypedModes.NamespaceTypes

/-! PostgreSQL 16.15 system type names. The native inventory gate checks every
name and typarray edge. Only bootstrap OIDs below FirstGenbkiObjectId are
reported numerically. The other identities use their exact namespace and
name, including the system views created during initdb. -/
namespace SQLean.PostgresGrammar.TypedModes.SystemTypes
open Advanced
abbrev Snapshot := NominalContract.Snapshot
open NominalContract (Identity)
abbrev Plan := TypeRequirements.Plan

private def fixed : List (String × Nat) :=
  [("bool",16), ("bytea",17), ("char",18), ("name",19), ("int8",20), ("int2",21), ("int2vector",22),
   ("int4",23), ("regproc",24), ("text",25), ("oid",26), ("tid",27), ("xid",28), ("cid",29),
   ("oidvector",30), ("pg_ddl_command",32), ("pg_type",71), ("pg_attribute",75), ("pg_proc",81),
   ("pg_class",83), ("json",114), ("xml",142), ("_xml",143), ("pg_node_tree",194), ("_json",199),
   ("_pg_type",210), ("table_am_handler",269), ("_pg_attribute",270), ("_xid8",271),
   ("_pg_proc",272), ("_pg_class",273), ("index_am_handler",325), ("point",600), ("lseg",601),
   ("path",602), ("box",603), ("polygon",604), ("line",628), ("_line",629), ("cidr",650),
   ("_cidr",651), ("float4",700), ("float8",701), ("unknown",705), ("circle",718), ("_circle",719),
   ("macaddr8",774), ("_macaddr8",775), ("money",790), ("_money",791), ("macaddr",829), ("inet",869),
   ("_bool",1000), ("_bytea",1001), ("_char",1002), ("_name",1003), ("_int2",1005),
   ("_int2vector",1006), ("_int4",1007), ("_regproc",1008), ("_text",1009), ("_tid",1010),
   ("_xid",1011), ("_cid",1012), ("_oidvector",1013), ("_bpchar",1014), ("_varchar",1015),
   ("_int8",1016), ("_point",1017), ("_lseg",1018), ("_path",1019), ("_box",1020), ("_float4",1021),
   ("_float8",1022), ("_polygon",1027), ("_oid",1028), ("aclitem",1033), ("_aclitem",1034),
   ("_macaddr",1040), ("_inet",1041), ("bpchar",1042), ("varchar",1043), ("date",1082),
   ("time",1083), ("timestamp",1114), ("_timestamp",1115), ("_date",1182), ("_time",1183),
   ("timestamptz",1184), ("_timestamptz",1185), ("interval",1186), ("_interval",1187),
   ("_numeric",1231), ("pg_database",1248), ("_cstring",1263), ("timetz",1266), ("_timetz",1270),
   ("bit",1560), ("_bit",1561), ("varbit",1562), ("_varbit",1563), ("numeric",1700),
   ("refcursor",1790), ("_refcursor",2201), ("regprocedure",2202), ("regoper",2203),
   ("regoperator",2204), ("regclass",2205), ("regtype",2206), ("_regprocedure",2207),
   ("_regoper",2208), ("_regoperator",2209), ("_regclass",2210), ("_regtype",2211), ("record",2249),
   ("cstring",2275), ("any",2276), ("anyarray",2277), ("void",2278), ("trigger",2279),
   ("language_handler",2280), ("internal",2281), ("anyelement",2283), ("_record",2287),
   ("anynonarray",2776), ("pg_authid",2842), ("pg_auth_members",2843), ("_txid_snapshot",2949),
   ("uuid",2950), ("_uuid",2951), ("txid_snapshot",2970), ("fdw_handler",3115), ("pg_lsn",3220),
   ("_pg_lsn",3221), ("tsm_handler",3310), ("pg_ndistinct",3361), ("pg_dependencies",3402),
   ("anyenum",3500), ("tsvector",3614), ("tsquery",3615), ("gtsvector",3642), ("_tsvector",3643),
   ("_gtsvector",3644), ("_tsquery",3645), ("regconfig",3734), ("_regconfig",3735),
   ("regdictionary",3769), ("_regdictionary",3770), ("jsonb",3802), ("_jsonb",3807),
   ("anyrange",3831), ("event_trigger",3838), ("int4range",3904), ("_int4range",3905),
   ("numrange",3906), ("_numrange",3907), ("tsrange",3908), ("_tsrange",3909), ("tstzrange",3910),
   ("_tstzrange",3911), ("daterange",3912), ("_daterange",3913), ("int8range",3926),
   ("_int8range",3927), ("pg_shseclabel",4066), ("jsonpath",4072), ("_jsonpath",4073),
   ("regnamespace",4089), ("_regnamespace",4090), ("regrole",4096), ("_regrole",4097),
   ("regcollation",4191), ("_regcollation",4192), ("int4multirange",4451), ("nummultirange",4532),
   ("tsmultirange",4533), ("tstzmultirange",4534), ("datemultirange",4535), ("int8multirange",4536),
   ("anymultirange",4537), ("anycompatiblemultirange",4538), ("pg_brin_bloom_summary",4600),
   ("pg_brin_minmax_multi_summary",4601), ("pg_mcv_list",5017), ("pg_snapshot",5038),
   ("_pg_snapshot",5039), ("xid8",5069), ("anycompatible",5077), ("anycompatiblearray",5078),
   ("anycompatiblenonarray",5079), ("anycompatiblerange",5080), ("pg_subscription",6101),
   ("_int4multirange",6150), ("_nummultirange",6151), ("_tsmultirange",6152),
   ("_tstzmultirange",6153), ("_datemultirange",6155), ("_int8multirange",6157)]

def oid? (id : Identity) : Option Nat := do
  guard (id.schema == "pg_catalog")
  fixed.lookup id.name

def known (schema name : Name) : Bool :=
  (schema == "pg_catalog" && InitialCatalog.catalogNames.contains name) ||
  (schema == "information_schema" && InitialCatalog.informationSchemaNames.contains name)

def clear (s : Snapshot) (name schema : Name) : Bool :=
  s.closedNamespaces.contains schema &&
  !s.otherTypes.contains ⟨schema,name⟩ && !s.relations.contains ⟨schema,name⟩ &&
  !s.enums.any (·.id == ⟨schema,name⟩)

/-- Only closed, vacant namespaces may precede the selected system type.
Explicit catalog entries block this shortcut, including opaque rows. -/
inductive First (s : Snapshot) (name : Name) : List Name → Name → Prop where
  | here (registered : known schema name = true) (free : clear s name schema = true) :
      First s name (schema :: tail) schema
  | next (empty : BoundTypes.absent s name head = true) (later : First s name tail schema) :
      First s name (head :: tail) schema

theorem First.ordered (h : First s name path schema) :
    known schema name = true ∧ clear s name schema = true ∧
    ∃ before after, path = before ++ schema :: after ∧
      ∀ ns ∈ before, BoundTypes.absent s name ns = true := by
  induction h with
  | here found vacant => exact ⟨found,vacant,[],_,rfl,by simp⟩
  | @next head tail schema gap _ ih =>
    obtain ⟨found,vacant,b,a,hp,_⟩ := ih
    exact ⟨found,vacant,head :: b,a,by simp_all⟩

private theorem blocked (h : known schema name = true) :
    BoundTypes.absent s name schema ≠ true := by
  simp only [known,Bool.or_eq_true] at h
  rcases h with l | r <;> simp only [BoundTypes.absent, *, Bool.not_true, Bool.and_false, Bool.false_and] <;> decide

theorem First.unique (a : First s n path x) (b : First s n path y) : x = y := by
  induction a with
  | here k _ =>
    cases b with
    | here => rfl
    | next gap => exact False.elim (blocked k gap)
  | next gap _ ih =>
    cases b with
    | here k => exact False.elim (blocked k gap)
    | next _ rest => exact ih rest

def locate (s : Snapshot) (n : Name) : (path : List Name) → Option {ns // First s n path ns}
  | [] => none
  | head :: rest => do
    if found : known head n then
      if free : clear s n head then return ⟨head,.here found free⟩
      none
    else if empty : BoundTypes.absent s n head then
      let ⟨ns,h⟩ ← locate s n rest
      return ⟨ns,.next empty h⟩
    else none

/-- In the pinned system inventories, exactly the types with a typarray
link have the same name prefixed by one underscore in the same schema.
An array can itself be named, but has no additional array companion. -/
def array? (schema name : Name) : Option Name :=
  if known schema ("_" ++ name) then some ("_" ++ name) else none

private def handler? (schema name : Name) : Option Name := do
  guard (schema == "pg_catalog")
  ["bpchar","varchar","time","timestamp","timestamptz","interval","timetz","bit","varbit","numeric"].find?
    (fun base => name == base || name == "_" ++ base)

inductive Outcome where
  | found (id : Identity) (many : Bool) (modifier : Int)
  | rejected (sqlstate : String)
  deriving Repr, BEq

/-- A GenericType reference to interval passes the raw field mask,
unlike the SQL INTERVAL(p) production which adds the full-range mask. -/
def interval (values : List Int) : ConversionContract.Lookup Int := do
  let mask :: rest := values | throw .outside
  unless [4,2,8,1024,2048,4096,6,1032,3080,7176,3072,7168,6144,32767].contains mask do
    throw (.sql "22023")
  match rest with
  | [] => return if mask == 32767 then -1 else mask * 65536 + 65535
  | [precision] =>
    if precision < 0 then throw (.sql "22023")
    return mask * 65536 + min 6 precision
  | _ => throw (.sql "22023")

/-- Use the ordinary modifier contract on the element type. Array decorations
do not change the modifier. Numeric scale uses eleven signed bits. -/
def packed (base : Name) (args : List Advanced.Expr) : ConversionContract.Lookup Int := do
  if base == "interval" then return ← interval (← TypeModifierContract.integerArguments args)
  let target : ObjectTypeName := ⟨⟨.named (some "pg_catalog") base,[]⟩,false,false,[]⟩
  let d ← TypeModifierContract.declaration none target args
  match base,d.modifierValues with
  | "numeric",[p] => return 4 + p * 65536
  | "numeric",[p,s] => return 4 + p * 65536 + s % 2048
  | "bpchar",[n] | "varchar",[n] => return n + 4
  | _,[n] => return n
  | _,_ => throw .outside

def arguments (p : Plan) : List Advanced.Expr :=
  if p.args.isEmpty then ConversionContract.modifierExprs p.target.base else p.args

private def modifiers (p : Plan) (schema name : Name) : Option Outcome := do
  let args := arguments p
  if args.isEmpty then return .found ⟨schema,name⟩ p.target.setOf (-1)
  let some base := handler? schema name | return .rejected "42601"
  match packed base args with
  | .ok m => return .found ⟨schema,name⟩ p.target.setOf m
  | .error (.sql code) => return .rejected code
  | .error .outside => none

def outcome (s : Snapshot) (p : Plan) (schema name : Name) : Option Outcome := do
  if p.target.arrayKeyword || !p.target.bounds.isEmpty then
    let some target := array? schema name | return .rejected "42704"
    guard (clear s target schema)
    return ← modifiers p schema target
  modifiers p schema name

private def snapshot (path closed : List Name) (database : Option Name := none) : Snapshot :=
  {searchPath := path, closedNamespaces := closed, database := database, enums := [], relations := []}

private def userEntries (xs : List TableNamespace.ObjectName) : List Identity :=
  xs.filterMap fun (ns,n) => if known ns n then none else some ⟨ns,n⟩

def inventory? (ctx : Context) (names : Option TableNamespace.State) : Option Snapshot := do
  guard (ctx.catalog.any List.isEmpty)
  if let some s := ctx.typeCatalog then
    guard (!ctx.initialTypes && names.isNone && decide (NominalContract.WellFormed s) &&
      SuppliedTypes.consistent s ctx.typeNamespaces && BoundTypes.coherent s ctx.typeBindings)
    return s
  if ctx.initialTypes then
    guard names.isNone
    return snapshot ["pg_catalog","public"] ["pg_catalog","public","information_schema","pg_toast"] (some "postgres")
  if let some ns := names then
    guard (TableNamespace.wellFormed ns && ns.searchPath.contains "pg_catalog")
    return {snapshot ns.searchPath ns.namespaces with
      relations := userEntries ns.relations, otherTypes := userEntries ns.types}
  -- With no path evidence only explicit pg_catalog qualification works.
  return snapshot [] ["pg_catalog"]

structure Resolution (ctx : Context) (names : Option TableNamespace.State) (t : RoutineTargetType) where
  catalog : Snapshot
  registered : inventory? ctx names = some catalog
  plan : Plan
  syntaxPlan : TypeRequirements.extract t = some plan
  name : Name
  path : List Name
  spelling : BoundTypes.path? plan catalog = some (name,path)
  schema : Name
  first : First catalog name path schema
  result : Outcome
  judgment : outcome catalog plan schema name = some result

theorem Resolution.unique (a b : Resolution ctx names t) : a.result = b.result := by
  obtain ⟨s,hs,p,hp,n,path,hpath,ns,hns,r,hr⟩ := a
  obtain ⟨s',hs',p',hp',n',path',hpath',ns',hns',r',hr'⟩ := b
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hpath.symm.trans hpath'))
  obtain rfl := hns.unique hns'
  exact Option.some.inj (hr.symm.trans hr')

def decide? (ctx : Context) (names : Option TableNamespace.State)
    (t : RoutineTargetType) : Option (Resolution ctx names t) := do
  let ⟨s,hs⟩ ← (inventory? ctx names).attach
  let ⟨p,hp⟩ ← (TypeRequirements.extract t).attach
  let ⟨(n,path),hpath⟩ ← (BoundTypes.path? p s).attach
  let ⟨ns,hns⟩ ← locate s n path
  let ⟨r,hr⟩ ← (outcome s p ns n).attach
  return ⟨s,hs,p,hp,n,path,hpath,ns,hns,r,hr⟩

end SQLean.PostgresGrammar.TypedModes.SystemTypes
