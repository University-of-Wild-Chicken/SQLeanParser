import SQLean.InitialCatalog.RoutineLookup
import SQLean.CatalogObjectContract.Spec

/-! COMMENT on pg_type and pg_cast addresses and shared database and tablespace objects.
Only names on the closed initial path participate. A pg_cast address
requires a physical row even if coercion between the types is possible. -/
namespace SQLean.InitialCatalog.Descriptions
open Advanced
open ConversionContract (Lookup)

def conditions :=
  ["Fresh PostgreSQL 16.15 UTF8 database postgres, bootstrap superuser sqlean_test, default search path, empty public schema, no temporary objects or event triggers.",
   "Complete stock pg_catalog type and array OIDs, no domains on this path. Stock pg_cast keys and OIDs, pg_type descriptions, and no pg_cast descriptions."]

-- BEGIN verified by scripts/check_initial_objects_cli.py
private def casts0 : List CatalogObjectContract.TypePair :=
  [⟨10000,20,21⟩, ⟨10001,20,23⟩, ⟨10002,20,700⟩, ⟨10003,20,701⟩,
   ⟨10004,20,1700⟩, ⟨10005,21,20⟩, ⟨10006,21,23⟩, ⟨10007,21,700⟩,
   ⟨10008,21,701⟩, ⟨10009,21,1700⟩, ⟨10010,23,20⟩, ⟨10011,23,21⟩,
   ⟨10012,23,700⟩, ⟨10013,23,701⟩, ⟨10014,23,1700⟩, ⟨10015,700,20⟩,
   ⟨10016,700,21⟩, ⟨10017,700,23⟩, ⟨10018,700,701⟩, ⟨10019,700,1700⟩,
   ⟨10020,701,20⟩, ⟨10021,701,21⟩, ⟨10022,701,23⟩, ⟨10023,701,700⟩,
   ⟨10024,701,1700⟩, ⟨10025,1700,20⟩, ⟨10026,1700,21⟩, ⟨10027,1700,23⟩,
   ⟨10028,1700,700⟩, ⟨10029,1700,701⟩, ⟨10030,790,1700⟩, ⟨10031,1700,790⟩,
   ⟨10032,23,790⟩, ⟨10033,20,790⟩, ⟨10034,23,16⟩, ⟨10035,16,23⟩,
   ⟨10036,5069,28⟩, ⟨10037,20,26⟩, ⟨10038,21,26⟩, ⟨10039,23,26⟩,
   ⟨10040,26,20⟩, ⟨10041,26,23⟩, ⟨10042,26,24⟩, ⟨10043,24,26⟩,
   ⟨10044,20,24⟩, ⟨10045,21,24⟩, ⟨10046,23,24⟩, ⟨10047,24,20⟩]

private def casts1 : List CatalogObjectContract.TypePair :=
  [⟨10048,24,23⟩, ⟨10049,24,2202⟩, ⟨10050,2202,24⟩, ⟨10051,26,2202⟩,
   ⟨10052,2202,26⟩, ⟨10053,20,2202⟩, ⟨10054,21,2202⟩, ⟨10055,23,2202⟩,
   ⟨10056,2202,20⟩, ⟨10057,2202,23⟩, ⟨10058,26,2203⟩, ⟨10059,2203,26⟩,
   ⟨10060,20,2203⟩, ⟨10061,21,2203⟩, ⟨10062,23,2203⟩, ⟨10063,2203,20⟩,
   ⟨10064,2203,23⟩, ⟨10065,2203,2204⟩, ⟨10066,2204,2203⟩, ⟨10067,26,2204⟩,
   ⟨10068,2204,26⟩, ⟨10069,20,2204⟩, ⟨10070,21,2204⟩, ⟨10071,23,2204⟩,
   ⟨10072,2204,20⟩, ⟨10073,2204,23⟩, ⟨10074,26,2205⟩, ⟨10075,2205,26⟩,
   ⟨10076,20,2205⟩, ⟨10077,21,2205⟩, ⟨10078,23,2205⟩, ⟨10079,2205,20⟩,
   ⟨10080,2205,23⟩, ⟨10081,26,4191⟩, ⟨10082,4191,26⟩, ⟨10083,20,4191⟩,
   ⟨10084,21,4191⟩, ⟨10085,23,4191⟩, ⟨10086,4191,20⟩, ⟨10087,4191,23⟩,
   ⟨10088,26,2206⟩, ⟨10089,2206,26⟩, ⟨10090,20,2206⟩, ⟨10091,21,2206⟩,
   ⟨10092,23,2206⟩, ⟨10093,2206,20⟩, ⟨10094,2206,23⟩, ⟨10095,26,3734⟩]

private def casts2 : List CatalogObjectContract.TypePair :=
  [⟨10096,3734,26⟩, ⟨10097,20,3734⟩, ⟨10098,21,3734⟩, ⟨10099,23,3734⟩,
   ⟨10100,3734,20⟩, ⟨10101,3734,23⟩, ⟨10102,26,3769⟩, ⟨10103,3769,26⟩,
   ⟨10104,20,3769⟩, ⟨10105,21,3769⟩, ⟨10106,23,3769⟩, ⟨10107,3769,20⟩,
   ⟨10108,3769,23⟩, ⟨10109,25,2205⟩, ⟨10110,1043,2205⟩, ⟨10111,26,4096⟩,
   ⟨10112,4096,26⟩, ⟨10113,20,4096⟩, ⟨10114,21,4096⟩, ⟨10115,23,4096⟩,
   ⟨10116,4096,20⟩, ⟨10117,4096,23⟩, ⟨10118,26,4089⟩, ⟨10119,4089,26⟩,
   ⟨10120,20,4089⟩, ⟨10121,21,4089⟩, ⟨10122,23,4089⟩, ⟨10123,4089,20⟩,
   ⟨10124,4089,23⟩, ⟨10125,25,1042⟩, ⟨10126,25,1043⟩, ⟨10127,1042,25⟩,
   ⟨10128,1042,1043⟩, ⟨10129,1043,25⟩, ⟨10130,1043,1042⟩, ⟨10131,18,25⟩,
   ⟨10132,18,1042⟩, ⟨10133,18,1043⟩, ⟨10134,19,25⟩, ⟨10135,19,1042⟩,
   ⟨10136,19,1043⟩, ⟨10137,25,18⟩, ⟨10138,1042,18⟩, ⟨10139,1043,18⟩,
   ⟨10140,25,19⟩, ⟨10141,1042,19⟩, ⟨10142,1043,19⟩, ⟨10143,18,23⟩]

private def casts3 : List CatalogObjectContract.TypePair :=
  [⟨10144,23,18⟩, ⟨10145,194,25⟩, ⟨10146,3361,17⟩, ⟨10147,3361,25⟩,
   ⟨10148,3402,17⟩, ⟨10149,3402,25⟩, ⟨10150,5017,17⟩, ⟨10151,5017,25⟩,
   ⟨10152,1082,1114⟩, ⟨10153,1082,1184⟩, ⟨10154,1083,1186⟩, ⟨10155,1083,1266⟩,
   ⟨10156,1114,1082⟩, ⟨10157,1114,1083⟩, ⟨10158,1114,1184⟩, ⟨10159,1184,1082⟩,
   ⟨10160,1184,1083⟩, ⟨10161,1184,1114⟩, ⟨10162,1184,1266⟩, ⟨10163,1186,1083⟩,
   ⟨10164,1266,1083⟩, ⟨10165,600,603⟩, ⟨10166,601,600⟩, ⟨10167,602,604⟩,
   ⟨10168,603,600⟩, ⟨10169,603,601⟩, ⟨10170,603,604⟩, ⟨10171,603,718⟩,
   ⟨10172,604,600⟩, ⟨10173,604,602⟩, ⟨10174,604,603⟩, ⟨10175,604,718⟩,
   ⟨10176,718,600⟩, ⟨10177,718,603⟩, ⟨10178,718,604⟩, ⟨10179,829,774⟩,
   ⟨10180,774,829⟩, ⟨10181,650,869⟩, ⟨10182,869,650⟩, ⟨10183,1560,1562⟩,
   ⟨10184,1562,1560⟩, ⟨10185,20,1560⟩, ⟨10186,23,1560⟩, ⟨10187,1560,20⟩,
   ⟨10188,1560,23⟩, ⟨10189,650,25⟩, ⟨10190,869,25⟩, ⟨10191,16,25⟩]

private def casts4 : List CatalogObjectContract.TypePair :=
  [⟨10192,142,25⟩, ⟨10193,25,142⟩, ⟨10194,650,1043⟩, ⟨10195,869,1043⟩,
   ⟨10196,16,1043⟩, ⟨10197,142,1043⟩, ⟨10198,1043,142⟩, ⟨10199,650,1042⟩,
   ⟨10200,869,1042⟩, ⟨10201,16,1042⟩, ⟨10202,142,1042⟩, ⟨10203,1042,142⟩,
   ⟨10204,1042,1042⟩, ⟨10205,1043,1043⟩, ⟨10206,1083,1083⟩, ⟨10207,1114,1114⟩,
   ⟨10208,1184,1184⟩, ⟨10209,1186,1186⟩, ⟨10210,1266,1266⟩, ⟨10211,1560,1560⟩,
   ⟨10212,1562,1562⟩, ⟨10213,1700,1700⟩, ⟨10214,114,3802⟩, ⟨10215,3802,114⟩,
   ⟨10216,3802,16⟩, ⟨10217,3802,1700⟩, ⟨10218,3802,21⟩, ⟨10219,3802,23⟩,
   ⟨10220,3802,20⟩, ⟨10221,3802,700⟩, ⟨10222,3802,701⟩, ⟨10223,3904,4451⟩,
   ⟨10224,3926,4536⟩, ⟨10225,3906,4532⟩, ⟨10226,3912,4535⟩, ⟨10227,3908,4533⟩,
   ⟨10228,3910,4534⟩]

private def casts : List CatalogObjectContract.TypePair :=
  casts0 ++ casts1 ++ casts2 ++ casts3 ++ casts4

private def typeDescriptions0 : List (Nat × String) :=
  [(16,"boolean, 'true'/'false'"),
   (17,"variable-length string, binary values escaped"),
   (18,"single character"),
   (19,"63-byte type for storing system identifiers"),
   (20,"~18 digit integer, 8-byte storage"),
   (21,"-32 thousand to 32 thousand, 2-byte storage"),
   (22,"array of int2, used in system tables"),
   (23,"-2 billion to 2 billion integer, 4-byte storage"),
   (24,"registered procedure"),
   (25,"variable-length string, no limit specified"),
   (26,"object identifier(oid), maximum 4 billion"),
   (27,"(block, offset), physical location of tuple"),
   (28,"transaction id"),
   (29,"command identifier type, sequence in transaction id"),
   (30,"array of oids, used in system tables"),
   (32,"internal type for passing CollectedCommand"),
   (114,"JSON stored as text"),
   (142,"XML content"),
   (194,"string representing an internal node tree"),
   (325,"pseudo-type for the result of an index AM handler function"),
   (600,"geometric point '(x, y)'"),
   (601,"geometric line segment '(pt1,pt2)'"),
   (602,"geometric path '(pt1,...)'"),
   (603,"geometric box '(lower left,upper right)'"),
   (604,"geometric polygon '(pt1,...)'"),
   (628,"geometric line"),
   (650,"network IP address/netmask, network address"),
   (700,"single-precision floating point number, 4-byte storage"),
   (701,"double-precision floating point number, 8-byte storage"),
   (705,"pseudo-type representing an undetermined type"),
   (718,"geometric circle '(center,radius)'"),
   (774,"XX:XX:XX:XX:XX:XX:XX:XX, MAC address"),
   (790,"monetary amounts, $d,ddd.cc"),
   (829,"XX:XX:XX:XX:XX:XX, MAC address"),
   (869,"IP address/netmask, host address, netmask optional"),
   (1033,"access control list"),
   (1042,"char(length), blank-padded string, fixed storage length"),
   (1043,"varchar(length), non-blank-padded string, variable storage length"),
   (1082,"date"),
   (1083,"time of day"),
   (1114,"date and time"),
   (1184,"date and time with time zone"),
   (1186,"@ <number> <units>, time interval"),
   (1266,"time of day with time zone"),
   (1560,"fixed-length bit string"),
   (1562,"variable-length bit string"),
   (1700,"numeric(precision, decimal), arbitrary precision number"),
   (1790,"reference to cursor (portal name)")]

private def typeDescriptions1 : List (Nat × String) :=
  [(2202,"registered procedure (with args)"),
   (2203,"registered operator"),
   (2204,"registered operator (with args)"),
   (2205,"registered class"),
   (2206,"registered type"),
   (2249,"pseudo-type representing any composite type"),
   (2275,"C-style string"),
   (2276,"pseudo-type representing any type"),
   (2277,"pseudo-type representing a polymorphic array type"),
   (2278,"pseudo-type for the result of a function with no real result"),
   (2279,"pseudo-type for the result of a trigger function"),
   (2280,"pseudo-type for the result of a language handler function"),
   (2281,"pseudo-type representing an internal data structure"),
   (2283,"pseudo-type representing a polymorphic base type"),
   (2776,"pseudo-type representing a polymorphic base type that is not an array"),
   (2950,"UUID datatype"),
   (2970,"txid snapshot"),
   (3115,"pseudo-type for the result of an FDW handler function"),
   (3220,"PostgreSQL LSN datatype"),
   (3310,"pseudo-type for the result of a tablesample method function"),
   (3361,"multivariate ndistinct coefficients"),
   (3402,"multivariate dependencies"),
   (3500,"pseudo-type representing a polymorphic base type that is an enum"),
   (3614,"text representation for text search"),
   (3615,"query representation for text search"),
   (3642,"GiST index internal text representation for text search"),
   (3734,"registered text search configuration"),
   (3769,"registered text search dictionary"),
   (3802,"Binary JSON"),
   (3831,"pseudo-type representing a range over a polymorphic base type"),
   (3838,"pseudo-type for the result of an event trigger function"),
   (3904,"range of integers"),
   (3906,"range of numerics"),
   (3908,"range of timestamps without time zone"),
   (3910,"range of timestamps with time zone"),
   (3912,"range of dates"),
   (3926,"range of bigints"),
   (4072,"JSON path"),
   (4089,"registered namespace"),
   (4096,"registered role"),
   (4191,"registered collation"),
   (4451,"multirange of integers"),
   (4532,"multirange of numerics"),
   (4533,"multirange of timestamps without time zone"),
   (4534,"multirange of timestamps with time zone"),
   (4535,"multirange of dates"),
   (4536,"multirange of bigints"),
   (4537,"pseudo-type representing a polymorphic base type that is a multirange")]

private def typeDescriptions2 : List (Nat × String) :=
  [(4538,"pseudo-type representing a multirange over a polymorphic common type"),
   (4600,"BRIN bloom summary"),
   (4601,"BRIN minmax-multi summary"),
   (5017,"multivariate MCV list"),
   (5038,"snapshot"),
   (5069,"full transaction id"),
   (5077,"pseudo-type representing a polymorphic common type"),
   (5078,"pseudo-type representing an array of polymorphic common type elements"),
   (5079,"pseudo-type representing a polymorphic common type that is not an array"),
   (5080,"pseudo-type representing a range over a polymorphic common type")]

private def typeDescriptions : List (Nat × String) :=
  typeDescriptions0 ++ typeDescriptions1 ++ typeDescriptions2
-- END verified

/-- Physical pg_cast addresses are shared by COMMENT and DROP. Coercion
by I/O or array conversion need not have a corresponding catalog row. -/
def castOid? (src dst : Nat) : Option Nat :=
  (casts.find? (fun pair => pair.first == src && pair.second == dst)).map (·.oid)

/-- The single pg_description or pg_shdescription key touched by a successful COMMENT.
A missing value represents absence of that key. -/
structure Change where
  address : SecurityLabelContract.Address
  before : Option String
  after : Option String

private def update (addr : SecurityLabelContract.Address) (old value : Option String) : Change :=
  ⟨addr,old,value.filter (!·.isEmpty)⟩

def rowsAt (addr : SecurityLabelContract.Address) (value : Option String) :
    List CatalogObjectContract.Description :=
  value.toList.map fun v => ⟨addr,v⟩

/-- On the projection to this key, the update is the ordinary object
contract's insert, replacement or deletion. Membership is unchanged. -/
theorem update_eq_storeComment (s : CatalogObjectContract.State)
    (addr : SecurityLabelContract.Address) (old value : Option String)
    (h : s.descriptions = rowsAt addr old) :
    CatalogObjectContract.storeComment s addr value =
      ⟨rowsAt addr (update addr old value).after,s.membership⟩ := by
  have same : (addr == addr) = true := by
    change (addr.catalog == addr.catalog && (addr.oid == addr.oid && addr.subId == addr.subId)) = true
    simp
  unfold CatalogObjectContract.storeComment update
  rw [h]
  cases value.filter (!·.isEmpty) <;> cases old <;> simp [rowsAt, same, bne]

private def typeOid (t : RoutineTargetType) : Lookup Nat :=
  RoutineLookup.inputOid ⟨none,.unspecified,t⟩

/-- These domain identities and empty comments come from the pinned
information_schema creation script. Their unqualified names are not
visible on the bootstrap search path. -/
private def informationDomain : RoutineTargetType → Option Nat
  | .named t => do
    guard (!t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty)
    let .named (some "information_schema") n := t.base.name | none
    [("cardinal_number",13324),("character_data",13327),("sql_identifier",13329),
      ("time_stamp",13335),("yes_or_no",13337)].lookup n
  | _ => none

private def resolve (target : ObjectReference) (value : Option String) : Lookup Change := do
  if value.any (·.contains (Char.ofNat 0)) then throw .outside
  match target with
  | .typeName domain t =>
    if let some oid := informationDomain t then return update ⟨"pg_type",oid,0⟩ none value
    let oid ← typeOid t
    -- Type lookup precedes the domain-kind requirement.
    if domain then throw (.sql "42809")
    return update ⟨"pg_type",oid,0⟩ (typeDescriptions.lookup oid) value
  | .cast a b =>
    let src ← typeOid a
    let dst ← typeOid b
    let some oid := castOid? src dst | throw (.sql "42704")
    return update ⟨"pg_cast",oid,0⟩ none value
  | _ => throw .outside

def conditionsFor (stmt : Statement) : List String :=
  conditions ++ match stmt with
  | .commentOn _ => ["Initial shared database and tablespace OIDs and the stock C-locale pg_shdescription rows."]
  | .catalogObject (.comment (.typeName _ t) _) =>
    if (informationDomain t).isSome then ["Stock information_schema domain OIDs and absent pg_type comments."] else []
  | _ => []

def evaluate (stmt : Statement) : Option (Except String Change) := do
  if let .commentOn cmd := stmt then
    let [n] := cmd.path | none
    guard (cmd.text.all fun t => !t.contains (Char.ofNat 0))
    match cmd.kind with
    | .database =>
      let (oid,old) ← [("postgres",(5,"default administrative connection database")),
        ("template0",(4,"unmodifiable empty database")),("template1",(1,"default template for new databases"))].lookup n
      return .ok (update ⟨"pg_database",oid,0⟩ (some old) cmd.text)
    | .tablespace =>
      let oid ← [("pg_default",1663),("pg_global",1664)].lookup n
      return .ok (update ⟨"pg_tablespace",oid,0⟩ none cmd.text)
    | _ => none
  let .catalogObject (.comment target value) := stmt | none
  match resolve target value with
  | .ok row => return .ok row
  | .error (.sql code) => return .error code
  | .error .outside => none

end SQLean.InitialCatalog.Descriptions
