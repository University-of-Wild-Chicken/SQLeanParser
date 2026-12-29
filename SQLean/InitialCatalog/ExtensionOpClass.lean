import SQLean.InitialCatalog.Operators
import SQLean.OperatorFamilyDefinitionContract.PrerequisiteJson

/-! Ordered failures for operator class and family DDL in a stock database.
The installer normally creates some of the referenced objects earlier in
the script. An isolated command has no such predecessors. -/
namespace SQLean.InitialCatalog.ExtensionOpClass
open Advanced OperatorFamilyDefinitionContract
open Lean (Json toJson)

/- The native driver regenerates this projection from pg_type, pg_proc and
pg_operator. The six OIDs in each comparison row are indexed by 'symbols'. -/
-- BEGIN class projection
private def stockTypes : List ConversionContract.TypeEntry :=
  [⟨16,"pg_catalog","bool","b",true,true,true,true,some 1000,false,1,true,"c"⟩,
   ⟨17,"pg_catalog","bytea","b",true,true,true,true,some 1001,false,-1,false,"i"⟩,
   ⟨18,"pg_catalog","char","b",true,true,true,true,some 1002,false,1,true,"c"⟩,
   ⟨19,"pg_catalog","name","b",true,true,true,true,some 1003,false,64,false,"c"⟩,
   ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
   ⟨21,"pg_catalog","int2","b",true,true,true,true,some 1005,false,2,true,"s"⟩,
   ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
   ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
   ⟨26,"pg_catalog","oid","b",true,true,true,true,some 1028,false,4,true,"i"⟩,
   ⟨650,"pg_catalog","cidr","b",true,true,true,true,some 651,false,-1,false,"i"⟩,
   ⟨700,"pg_catalog","float4","b",true,true,true,true,some 1021,false,4,true,"i"⟩,
   ⟨701,"pg_catalog","float8","b",true,true,true,true,some 1022,false,8,true,"d"⟩,
   ⟨774,"pg_catalog","macaddr8","b",true,true,true,true,some 775,false,8,false,"i"⟩,
   ⟨790,"pg_catalog","money","b",true,true,true,true,some 791,false,8,true,"d"⟩,
   ⟨829,"pg_catalog","macaddr","b",true,true,true,true,some 1040,false,6,false,"i"⟩,
   ⟨869,"pg_catalog","inet","b",true,true,true,true,some 1041,false,-1,false,"i"⟩,
   ⟨1007,"pg_catalog","_int4","b",true,true,true,true,none,true,-1,false,"i"⟩,
   ⟨1042,"pg_catalog","bpchar","b",true,true,true,true,some 1014,false,-1,false,"i"⟩,
   ⟨1043,"pg_catalog","varchar","b",true,true,true,true,some 1015,false,-1,false,"i"⟩,
   ⟨1082,"pg_catalog","date","b",true,true,true,true,some 1182,false,4,true,"i"⟩,
   ⟨1083,"pg_catalog","time","b",true,true,true,true,some 1183,false,8,true,"d"⟩,
   ⟨1114,"pg_catalog","timestamp","b",true,true,true,true,some 1115,false,8,true,"d"⟩,
   ⟨1184,"pg_catalog","timestamptz","b",true,true,true,true,some 1185,false,8,true,"d"⟩,
   ⟨1186,"pg_catalog","interval","b",true,true,true,true,some 1187,false,16,false,"d"⟩,
   ⟨1266,"pg_catalog","timetz","b",true,true,true,true,some 1270,false,12,false,"d"⟩,
   ⟨1560,"pg_catalog","bit","b",true,true,true,true,some 1561,false,-1,false,"i"⟩,
   ⟨1562,"pg_catalog","varbit","b",true,true,true,true,some 1563,false,-1,false,"i"⟩,
   ⟨1700,"pg_catalog","numeric","b",true,true,true,true,some 1231,false,-1,false,"i"⟩,
   ⟨2281,"pg_catalog","internal","p",true,true,true,true,none,false,8,true,"d"⟩,
   ⟨2950,"pg_catalog","uuid","b",true,true,true,true,some 2951,false,16,false,"c"⟩,
   ⟨3500,"pg_catalog","anyenum","p",true,true,true,true,none,false,4,true,"i"⟩]

private def comparators : List (Nat × Name × Nat) :=
  [(350,"btint2cmp",21),
   (351,"btint4cmp",23),
   (354,"btfloat4cmp",700),
   (355,"btfloat8cmp",701),
   (356,"btoidcmp",26),
   (358,"btcharcmp",18),
   (359,"btnamecmp",19),
   (360,"bttextcmp",25),
   (377,"cash_cmp",790),
   (836,"macaddr_cmp",829),
   (842,"btint8cmp",20),
   (926,"network_cmp",869),
   (1078,"bpcharcmp",1042),
   (1092,"date_cmp",1082),
   (1107,"time_cmp",1083),
   (1314,"timestamptz_cmp",1184),
   (1315,"interval_cmp",1186),
   (1358,"timetz_cmp",1266),
   (1596,"bitcmp",1560),
   (1672,"varbitcmp",1562),
   (1693,"btboolcmp",16),
   (1954,"byteacmp",17),
   (2045,"timestamp_cmp",1114),
   (2960,"uuid_cmp",2950),
   (4119,"macaddr8_cmp",774)]

private def comparisonIds : List (Nat × Nat × List Nat) :=
  [(16,16,[58,1694,91,1695,59,85]),
   (17,17,[1957,1958,1955,1960,1959,1956]),
   (18,18,[631,632,92,634,633,630]),
   (19,19,[660,661,93,663,662,643]),
   (19,25,[255,256,254,257,258,259]),
   (20,20,[412,414,410,415,413,411]),
   (20,21,[1870,1872,1868,1873,1871,1869]),
   (20,23,[418,420,416,430,419,417]),
   (21,20,[1864,1866,1862,1867,1865,1863]),
   (21,21,[95,522,94,524,520,519]),
   (21,23,[534,540,532,542,536,538]),
   (23,20,[37,80,15,82,76,36]),
   (23,21,[535,541,533,543,537,539]),
   (23,23,[97,523,96,525,521,518]),
   (25,19,[261,262,260,263,264,265]),
   (25,25,[664,665,98,667,666,531]),
   (26,26,[609,611,607,612,610,608]),
   (700,700,[622,624,620,625,623,621]),
   (700,701,[1122,1124,1120,1125,1123,1121]),
   (701,700,[1132,1134,1130,1135,1133,1131]),
   (701,701,[672,673,670,675,674,671]),
   (774,774,[3364,3365,3362,3367,3366,3363]),
   (790,790,[902,904,900,905,903,901]),
   (829,829,[1222,1223,1220,1225,1224,1221]),
   (869,869,[1203,1204,1201,1206,1205,1202]),
   (1042,1042,[1058,1059,1054,1061,1060,1057]),
   (1082,1082,[1095,1096,1093,1098,1097,1094]),
   (1082,1114,[2345,2346,2347,2348,2349,2350]),
   (1082,1184,[2358,2359,2360,2361,2362,2363]),
   (1083,1083,[1110,1111,1108,1113,1112,1109]),
   (1114,1082,[2371,2372,2373,2374,2375,2376]),
   (1114,1114,[2062,2063,2060,2065,2064,2061]),
   (1114,1184,[2534,2535,2536,2537,2538,2539]),
   (1184,1082,[2384,2385,2386,2387,2388,2389]),
   (1184,1114,[2540,2541,2542,2543,2544,2545]),
   (1184,1184,[1322,1323,1320,1325,1324,1321]),
   (1186,1186,[1332,1333,1330,1335,1334,1331]),
   (1266,1266,[1552,1553,1550,1555,1554,1551]),
   (1560,1560,[1786,1788,1784,1789,1787,1785]),
   (1562,1562,[1806,1808,1804,1809,1807,1805]),
   (1700,1700,[1754,1755,1752,1757,1756,1753]),
   (2950,2950,[2974,2976,2972,2977,2975,2973]),
   (3500,3500,[3518,3520,3516,3521,3519,3517])]

private def other : List Operator :=
  [⟨439,"pg_catalog","%",20,20,20⟩,
   ⟨529,"pg_catalog","%",21,21,21⟩,
   ⟨530,"pg_catalog","%",23,23,23⟩,
   ⟨3552,"pg_catalog","&&",869,869,16⟩,
   ⟨1762,"pg_catalog","%",1700,1700,1700⟩]
-- END class projection

private def symbols := ["<","<=","=",">=",">","<>"]

private def operators : List Operator :=
  other ++ comparisonIds.flatMap fun (l,r,ids) =>
    (symbols.zip ids).map fun (sym,oid) => ⟨oid,"pg_catalog",sym,l,r,16⟩

private def functions : List ConversionContract.Proc :=
  comparators.map fun (oid,n,t) => ⟨oid,"pg_catalog",n,[t,t],23,"f",false,"i",true,true,true⟩

private def methods : List Method :=
  [⟨"btree",403,"i",5,5,5,false,false,"btree"⟩,
   ⟨"hash",405,"i",1,3,3,false,false,"hash"⟩,
   ⟨"gist",783,"i",0,11,10,true,true,"gist"⟩,
   ⟨"gin",2742,"i",0,7,7,false,true,"gin"⟩]

/-- Member lookup is exact, without coercion or polymorphic dispatch. The
closed operator entries include all pairs of the represented argument OIDs.
The function inventory can be extended by names absent from the entire
routine namespace, never by the absence of an entry in 'comparators'. -/
private def types (missing : List Name) (items : List OperatorFamilyMember) : Types :=
  let absent := items.filterMap fun
    | .support _ _ f => do
      let n ← f.path.getLast?
      guard (TableNamespace.idOK n && !routineNames.contains n)
      return n
    | _ => none
  { superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"]
    closedTypes := stockTypes.map (·.name) ++ missing
    closedFunctions := (functions.map (·.name) ++ absent).eraseDups
    types := stockTypes, functions, languages := [], casts := [], transforms := [] }

private def initial (n : Name) : State :=
  { actor := "sqlean_test", database := "postgres", schemas := ["pg_catalog","public"]
    ownedRoles := ["sqlean_test"], ownedSchemas := ["public"], createSchemas := ["public"]
    creationSchema := some "public", methods, closedNames := [n]
    closedOperators := symbols ++ ["&&","%"], operators
    defaults := [], families := [], classes := [], members := []
    protectedObjects := [], restrictedObjects := [] }

structure LookupContext where
  state : State
  catalog : Types
  stage : String
  input : Option Nat

private def object? : List Name → Option OpMemberRef
  | [n] => some ⟨none,n⟩
  | [ns,n] => if ["pg_catalog","public"].contains ns then some ⟨some ns,n⟩ else none
  | _ => none

/-- The projection is read only up to the first failed lookup. ALTER never
crosses a visible family. A missing class input is resolved before its
family. With an existing input, leave explicit families and sort families
to a larger snapshot. -/
def context? (cmd : OperatorFamilyDefinition) : Option LookupContext := do
  let target ← object? cmd.name
  guard (TableNamespace.idOK target.name && methods.any (·.name == cmd.method))
  let s := initial target.name
  match cmd.change with
  | .add _ | .remove _ =>
    guard (!Operators.present false cmd.method target)
    return ⟨s,types [] [],"family",none⟩
  | .createClass _ input family items =>
    guard (target.schema.all (· == "public"))
    let .named t := input | none
    let (ns,n) ← ConversionContract.typeName t.lookupType.name.scalarBase
    guard (TableNamespace.idOK n && ns.all (fun x => x == "pg_catalog" || x == "public"))
    if !catalogNames.contains n then
      return ⟨s,types [n] [],"input",none⟩
    guard (["gin","gist"].contains cmd.method && family.isNone)
    guard (items.all fun
      | .operator _ path sides order => order.isNone && (object? path).isSome &&
          sides.all (fun lr => lr.1.isSome && lr.2.isSome)
      | .support _ _ fn => (object? fn.path).isSome && fn.arguments.any
          (fun args => args.all fun a => a.name.isNone && a.mode == .unspecified)
      | .storage _ => true)
    let cat := types [] items
    let .ok row := ConversionContract.resolveType cat input | none
    return ⟨s,cat,"member",some row.oid⟩
  | _ => none

structure Refutation (stmt : Advanced.Statement) where
  cmd : OperatorFamilyDefinition
  parsed : Prerequisites.command? stmt = some cmd
  context : LookupContext
  stock : context? cmd = some context
  valid : legal context.state context.catalog = true
  code : String
  failed : OperatorFamilyDefinitionContract.apply context.state context.catalog cmd = .error (.sql code)

theorem Refutation.excludes (r : Refutation stmt) :
    ¬ Nonempty (Certificate (some r.context.state) (some r.context.catalog) r.cmd) :=
  fun ⟨cert⟩ => sqlstate_excludes_certificate _ _ _ _ r.failed cert

def check? (stmt : Advanced.Statement) : Option (Refutation stmt) := do
  let ⟨cmd,parsed⟩ ← (Prerequisites.command? stmt).attach
  let ⟨scope,stock⟩ ← (context? cmd).attach
  if valid : legal scope.state scope.catalog then
    match failed : OperatorFamilyDefinitionContract.apply scope.state scope.catalog cmd with
    | .error (.sql code) =>
      guard (code == if scope.input.isSome then "42883" else "42704")
      return ⟨cmd,parsed,scope,stock,valid,code,failed⟩
    | _ => none
  else none

def Refutation.json (r : Refutation stmt) : Json :=
  Json.mkObj [("object",toJson r.cmd.name),("method",toJson r.cmd.method),
    ("stage",toJson r.context.stage),("inputOid",toJson r.context.input)]

def Refutation.conditions (_ : Refutation stmt) := Operators.conditions ++
  ["Independent operator DDL in empty public before any extension SQL, using PostgreSQL 16.15 handler descriptors and exact catalog member signatures."]

end SQLean.InitialCatalog.ExtensionOpClass
