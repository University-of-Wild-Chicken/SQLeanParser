import SQLean.ConversionContract.Checker
import SQLean.ConversionContract.Json
import SQLean.InitialCatalog.Descriptions
import SQLean.InitialCatalog.StandaloneUtility

/-! Conditional cast and transform lookup on an unmodified PostgreSQL
16.15 installation. Each answer includes a command-local inventory
which can be replayed through the explicit conversion checker. -/
namespace SQLean.InitialCatalog.CastLookup
open Advanced ConversionContract
open Lean (Json toJson)

def relevant : Advanced.Statement → Bool
  | .conversionDDL _ => true
  | _ => false

-- The native replay compares both lists against pg_type, pg_cast and
-- pg_depend, including every directed pair in the scalar domain.
private def scalars : List TypeEntry := [
  ⟨16,"pg_catalog","bool","b",true,true,true,true,some 1000,false,1,true,"c"⟩,
  ⟨17,"pg_catalog","bytea","b",true,true,true,true,some 1001,false,-1,false,"i"⟩,
  ⟨19,"pg_catalog","name","b",true,true,true,true,some 1003,false,64,false,"c"⟩,
  ⟨20,"pg_catalog","int8","b",true,true,true,true,some 1016,false,8,true,"d"⟩,
  ⟨21,"pg_catalog","int2","b",true,true,true,true,some 1005,false,2,true,"s"⟩,
  ⟨23,"pg_catalog","int4","b",true,true,true,true,some 1007,false,4,true,"i"⟩,
  ⟨25,"pg_catalog","text","b",true,true,true,true,some 1009,false,-1,false,"i"⟩,
  ⟨114,"pg_catalog","json","b",true,true,true,true,some 199,false,-1,false,"i"⟩,
  ⟨700,"pg_catalog","float4","b",true,true,true,true,some 1021,false,4,true,"i"⟩,
  ⟨701,"pg_catalog","float8","b",true,true,true,true,some 1022,false,8,true,"d"⟩,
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
  ⟨2950,"pg_catalog","uuid","b",true,true,true,true,some 2951,false,16,false,"c"⟩,
  ⟨3802,"pg_catalog","jsonb","b",true,true,true,true,some 3807,false,-1,false,"i"⟩]

private def casts : List CastRow := [
  ⟨20,21,"f","a",some 714,[],true,false,false,some 10000,some 0⟩,
  ⟨20,23,"f","a",some 480,[],true,false,false,some 10001,some 0⟩,
  ⟨20,700,"f","i",some 652,[],true,false,false,some 10002,some 0⟩,
  ⟨20,701,"f","i",some 482,[],true,false,false,some 10003,some 0⟩,
  ⟨20,1700,"f","i",some 1781,[],true,false,false,some 10004,some 0⟩,
  ⟨21,20,"f","i",some 754,[],true,false,false,some 10005,some 0⟩,
  ⟨21,23,"f","i",some 313,[],true,false,false,some 10006,some 0⟩,
  ⟨21,700,"f","i",some 236,[],true,false,false,some 10007,some 0⟩,
  ⟨21,701,"f","i",some 235,[],true,false,false,some 10008,some 0⟩,
  ⟨21,1700,"f","i",some 1782,[],true,false,false,some 10009,some 0⟩,
  ⟨23,20,"f","i",some 481,[],true,false,false,some 10010,some 0⟩,
  ⟨23,21,"f","a",some 314,[],true,false,false,some 10011,some 0⟩,
  ⟨23,700,"f","i",some 318,[],true,false,false,some 10012,some 0⟩,
  ⟨23,701,"f","i",some 316,[],true,false,false,some 10013,some 0⟩,
  ⟨23,1700,"f","i",some 1740,[],true,false,false,some 10014,some 0⟩,
  ⟨700,20,"f","a",some 653,[],true,false,false,some 10015,some 0⟩,
  ⟨700,21,"f","a",some 238,[],true,false,false,some 10016,some 0⟩,
  ⟨700,23,"f","a",some 319,[],true,false,false,some 10017,some 0⟩,
  ⟨700,701,"f","i",some 311,[],true,false,false,some 10018,some 0⟩,
  ⟨700,1700,"f","a",some 1742,[],true,false,false,some 10019,some 0⟩,
  ⟨701,20,"f","a",some 483,[],true,false,false,some 10020,some 0⟩,
  ⟨701,21,"f","a",some 237,[],true,false,false,some 10021,some 0⟩,
  ⟨701,23,"f","a",some 317,[],true,false,false,some 10022,some 0⟩,
  ⟨701,700,"f","a",some 312,[],true,false,false,some 10023,some 0⟩,
  ⟨701,1700,"f","a",some 1743,[],true,false,false,some 10024,some 0⟩,
  ⟨1700,20,"f","a",some 1779,[],true,false,false,some 10025,some 0⟩,
  ⟨1700,21,"f","a",some 1783,[],true,false,false,some 10026,some 0⟩,
  ⟨1700,23,"f","a",some 1744,[],true,false,false,some 10027,some 0⟩,
  ⟨1700,700,"f","i",some 1745,[],true,false,false,some 10028,some 0⟩,
  ⟨1700,701,"f","i",some 1746,[],true,false,false,some 10029,some 0⟩,
  ⟨23,16,"f","e",some 2557,[],true,false,false,some 10034,some 0⟩,
  ⟨16,23,"f","e",some 2558,[],true,false,false,some 10035,some 0⟩,
  ⟨25,1042,"b","i",none,[],true,false,false,some 10125,some 0⟩,
  ⟨25,1043,"b","i",none,[],true,false,false,some 10126,some 0⟩,
  ⟨1042,25,"f","i",some 401,[],true,false,false,some 10127,some 0⟩,
  ⟨1042,1043,"f","i",some 401,[],true,false,false,some 10128,some 0⟩,
  ⟨1043,25,"b","i",none,[],true,false,false,some 10129,some 0⟩,
  ⟨1043,1042,"b","i",none,[],true,false,false,some 10130,some 0⟩,
  ⟨19,25,"f","i",some 406,[],true,false,false,some 10134,some 0⟩,
  ⟨19,1042,"f","a",some 408,[],true,false,false,some 10135,some 0⟩,
  ⟨19,1043,"f","a",some 1401,[],true,false,false,some 10136,some 0⟩,
  ⟨25,19,"f","i",some 407,[],true,false,false,some 10140,some 0⟩,
  ⟨1042,19,"f","i",some 409,[],true,false,false,some 10141,some 0⟩,
  ⟨1043,19,"f","i",some 1400,[],true,false,false,some 10142,some 0⟩,
  ⟨1082,1114,"f","i",some 2024,[],true,false,false,some 10152,some 0⟩,
  ⟨1082,1184,"f","i",some 1174,[],true,false,false,some 10153,some 0⟩,
  ⟨1083,1186,"f","i",some 1370,[],true,false,false,some 10154,some 0⟩,
  ⟨1083,1266,"f","i",some 2047,[],true,false,false,some 10155,some 0⟩,
  ⟨1114,1082,"f","a",some 2029,[],true,false,false,some 10156,some 0⟩,
  ⟨1114,1083,"f","a",some 1316,[],true,false,false,some 10157,some 0⟩,
  ⟨1114,1184,"f","i",some 2028,[],true,false,false,some 10158,some 0⟩,
  ⟨1184,1082,"f","a",some 1178,[],true,false,false,some 10159,some 0⟩,
  ⟨1184,1083,"f","a",some 2019,[],true,false,false,some 10160,some 0⟩,
  ⟨1184,1114,"f","a",some 2027,[],true,false,false,some 10161,some 0⟩,
  ⟨1184,1266,"f","a",some 1388,[],true,false,false,some 10162,some 0⟩,
  ⟨1186,1083,"f","a",some 1419,[],true,false,false,some 10163,some 0⟩,
  ⟨1266,1083,"f","a",some 2046,[],true,false,false,some 10164,some 0⟩,
  ⟨1560,1562,"b","i",none,[],true,false,false,some 10183,some 0⟩,
  ⟨1562,1560,"b","i",none,[],true,false,false,some 10184,some 0⟩,
  ⟨20,1560,"f","e",some 2075,[],true,false,false,some 10185,some 0⟩,
  ⟨23,1560,"f","e",some 1683,[],true,false,false,some 10186,some 0⟩,
  ⟨1560,20,"f","e",some 2076,[],true,false,false,some 10187,some 0⟩,
  ⟨1560,23,"f","e",some 1684,[],true,false,false,some 10188,some 0⟩,
  ⟨16,25,"f","a",some 2971,[],true,false,false,some 10191,some 0⟩,
  ⟨16,1043,"f","a",some 2971,[],true,false,false,some 10196,some 0⟩,
  ⟨16,1042,"f","a",some 2971,[],true,false,false,some 10201,some 0⟩,
  ⟨1042,1042,"f","i",some 668,[],true,false,false,some 10204,some 0⟩,
  ⟨1043,1043,"f","i",some 669,[],true,false,false,some 10205,some 0⟩,
  ⟨1083,1083,"f","i",some 1968,[],true,false,false,some 10206,some 0⟩,
  ⟨1114,1114,"f","i",some 1961,[],true,false,false,some 10207,some 0⟩,
  ⟨1184,1184,"f","i",some 1967,[],true,false,false,some 10208,some 0⟩,
  ⟨1186,1186,"f","i",some 1200,[],true,false,false,some 10209,some 0⟩,
  ⟨1266,1266,"f","i",some 1969,[],true,false,false,some 10210,some 0⟩,
  ⟨1560,1560,"f","i",some 1685,[],true,false,false,some 10211,some 0⟩,
  ⟨1562,1562,"f","i",some 1687,[],true,false,false,some 10212,some 0⟩,
  ⟨1700,1700,"f","i",some 1703,[],true,false,false,some 10213,some 0⟩,
  ⟨114,3802,"i","a",none,[],true,false,false,some 10214,some 0⟩,
  ⟨3802,114,"i","a",none,[],true,false,false,some 10215,some 0⟩,
  ⟨3802,16,"f","e",some 3556,[],true,false,false,some 10216,some 0⟩,
  ⟨3802,1700,"f","e",some 3449,[],true,false,false,some 10217,some 0⟩,
  ⟨3802,21,"f","e",some 3450,[],true,false,false,some 10218,some 0⟩,
  ⟨3802,23,"f","e",some 3451,[],true,false,false,some 10219,some 0⟩,
  ⟨3802,20,"f","e",some 3452,[],true,false,false,some 10220,some 0⟩,
  ⟨3802,700,"f","e",some 3453,[],true,false,false,some 10221,some 0⟩,
  ⟨3802,701,"f","e",some 2580,[],true,false,false,some 10222,some 0⟩]

private def empty : State :=
  { superuser := true, searchPath := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"]
    closedTypes := scalars.map (·.name), types := scalars, closedFunctions := []
    functions := [], languages := [], casts := [], transforms := [] }

/-- Project just the resolved scalar identities and the ordered cast key.
A physical row is necessary even if coercion by I/O would work. -/
private def pair (a b : RoutineTargetType) : Option State := do
  let src ← (resolveType empty a).toOption
  let dst ← (resolveType empty b).toOption
  let types := [src,dst].eraseDups
  let rows := casts.filter fun c => c.source == src.oid && c.target == dst.oid
  guard (rows.head?.bind (·.oid?) == Descriptions.castOid? src.oid dst.oid)
  return {empty with types, closedTypes := types.map (·.name), casts := rows}

/-- A missing language precedes resolution of either transform arm.
The absence check is conditional on the stock language inventory. -/
private def transform (t : RoutineTargetType) (lang : Name) : Option State := do
  guard (nameOk lang && !["internal","sql","c","plpgsql"].contains lang)
  let ty ← (resolveType empty t).toOption
  return {empty with types := [ty], closedTypes := [ty.name]}

def inventory : ConversionDDL → Option State
  | .dropCast _ a b _ => pair a b
  | .createCast a b (.function f) _ => do
    let s ← pair a b
    let n ← f.path.getLast?
    -- The handler is resolved before duplicate detection. Never infer
    -- absence from an incomplete overload or argument type inventory.
    guard (nameOk n && !routineNames.contains n && f.arguments.isNone && f.indirection.isEmpty)
    return {s with closedFunctions := [n]}
  | .dropTransform _ t lang _ | .createTransform _ t lang .. => transform t lang
  | _ => none

/-- IF EXISTS cannot skip a pinned row. Even CASCADE needs an
unpinned root, and both endpoint lookups exclude a missing type. -/
theorem pinned {s a b x y row guardFlag cascade after}
    (src : resolveType s a = .ok x) (dst : resolveType s b = .ok y)
    (present : castEntry s x y = some row) (fixed : row.pinned = true) :
    ¬ Transition s (.dropCast guardFlag a b cascade) after := by
  intro step
  cases step <;> simp_all [typeMissing]

private def excludes? (s : State) (cmd : ConversionDDL) (code : String) :
    Option (PLift (∀ after, ¬ Transition s cmd after)) := do
  if let some witness := refuteIdentity? s cmd code then
    return ⟨fun _ => witness.down.excludes⟩
  guard (code == "2BP01")
  match hc : cmd with
  | .dropCast _ a b _ =>
    match ha : resolveType s a, hb : resolveType s b with
    | .ok x, .ok y =>
      match hp : castEntry s x y with
      | none => none
      | some row =>
        if fixed : row.pinned then
          return ⟨by rw [hc]; exact fun _ => pinned ha hb hp fixed⟩
        none
    | _, _ => none
  | _ => none

inductive Decision (s : State) (cmd : ConversionDDL) where
  | skipped (step : Transition s cmd s)
  | refused (code : String) (failure : SelectContract.Diagnostic)
      (observed : check (some s) cmd = .error (.invalid failure))
      (matchesCode : failure.code = "postgresql." ++ code)
      (excluded : ∀ after, ¬ Transition s cmd after)

private def decide? (s : State) (cmd : ConversionDDL) : Option (Decision s cmd) := do
  match result : check (some s) cmd with
  | .ok c =>
    if same : c.after = s then
      have before : s = c.before := Option.some.inj c.supplied
      return .skipped (by simpa only [← before,same] using c.step)
    none
  | .error (.invalid d) =>
    let code := (d.code.dropPrefix "postgresql.").toString
    if eq : d.code = "postgresql." ++ code then
      return .refused code d result eq (← excludes? s cmd code).down
    none
  | _ => none

structure Certificate (schema reason : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts schema = true
  pending : reason = "conversion.catalog"
  cmd : ConversionDDL
  parsed : stmt = .conversionDDL cmd
  state : State
  projected : inventory cmd = some state
  consistent : legal state = true
  decision : Decision state cmd

def check? (schema reason : String) (stmt : Advanced.Statement) :
    Option (Certificate schema reason stmt) := do
  if compact : StandaloneUtility.accepts schema then
    if pending : reason = "conversion.catalog" then
      match parsed : stmt with
      | .conversionDDL cmd =>
        match projected : inventory cmd with
        | some s =>
          if ok : legal s then
            return ⟨compact,pending,cmd,parsed,s,projected,ok,← decide? s cmd⟩
          none
        | none => none
      | _ => none
    else none
  else none

def Certificate.issue (c : Certificate schema reason stmt) : Option String :=
  match c.decision with
  | .skipped .. => none
  | .refused code .. => some code

def Certificate.unchanged (c : Certificate schema reason stmt) := c.issue.isNone

def Certificate.conditions (_ : Certificate schema reason stmt) := [
  "PostgreSQL 16.15 in postgres with bootstrap superuser sqlean_test, stock pg_catalog before empty public, no temporary objects, concurrent changes or event triggers.",
  "The displayed type identities, layouts, named handler visibility and directed cast key are complete for this command. Stock casts below OID 12000 are pinned. Only internal, c, sql and plpgsql are installed languages. No transforms exist."]

def Certificate.json (c : Certificate schema reason stmt) : Json :=
  let action := match c.cmd with
    | .createCast .. => "create-cast"
    | .dropCast .. => "drop-cast"
    | .createTransform .. => "create-transform"
    | .dropTransform .. => "drop-transform"
  Json.mkObj [("kind",toJson action),("sqlstate",toJson c.issue),("before",toJson c.state),
    ("after",if c.unchanged then toJson c.state else .null)]

end SQLean.InitialCatalog.CastLookup
