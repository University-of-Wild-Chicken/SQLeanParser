import SQLean.InitialCatalog.FunctionInventory
import SQLean.SearchDefinitionContract.Spec
import SQLean.PostgresEncoding
import SQLean.InitialCatalog.Descriptions
import SQLean.InitialCatalog.Collations
import SQLean.InitialCatalog.Operators
import SQLean.CatalogObjectContract.Spec
import SQLean.EventTriggerContract.Spec
import SQLean.CollationDefinitionContract.Spec

/-! Catalog object lookup in the unmodified initial database. Each command
starts independently. Establish the first missing component before looking at
rename destinations, handler options or membership dependents. -/
namespace SQLean.InitialCatalog.Objects
open Advanced
open ConversionContract (Lookup)

def profileName := "sqlean-pg16-initial-objects-v0.1"

def conditions := ["Fresh PostgreSQL 16.15 UTF8 database postgres with bootstrap superuser sqlean_test, default search path, no user objects and only the stock plpgsql extension.",
  "Current and session roles are the bootstrap owner. Stock roles, schemas, languages, access methods, operator groups, routine and type OIDs. No large objects, foreign objects, event triggers, extended statistics, publications or subscriptions.",
  "Stock pg_catalog type, operator and pg_cast OIDs below PostgreSQL 16.15 FirstUnpinnedObjectId (12000) are pinned. No domains on the initial path. The exact int2, int4, int8 and array operator keys match the initial inventory.",
  "The stock encoding aliases, encoding IDs and conversion functions match PostgreSQL 16.15.",
  "The stock int4 and bit operators, SQL transform support signatures, and installed ICU and libc collation versions match the pinned Ubuntu 16.15 observations.",
  "Stock operator, conversion, language, event tag and text search inventories. The collation name projection is checked against installed locales.",
  "Dictionary initialization uses the pinned PostgreSQL 16.15 tsearch_data sample files, checked by SHA-256 in the initial catalog object replay."]

def conditionsFor (stmt : Advanced.Statement) : List String :=
  conditions ++ match stmt with
  | .objectRemoval ⟨.named .tsDictionary _,_,false⟩ =>
    ["Every stock stemming dictionary is referenced by a stock text search configuration."]
  | .catalogObject (.comment (.typeName ..) _) =>
    ["The information_schema type inventory contains only its stock relation types, domains and array companions."]
  | .statistics (.create ..) => ["allow_system_table_mods is off."]
  | .searchDefinition c =>
    if c.options.any (·.name == "stopwords") then
      ["The PostgreSQL 16.15 stop list filenames match the stock installation, and English, French and Italian lists have their pinned SHA-256 digests."]
    else if c.options.any (·.name == "dictfile") then
      ["The installed .dict inventory is exactly ispell_sample, hunspell_sample_long and hunspell_sample_num."]
    else if c.options.any (fun o => o.value.any (· matches .name ["pg_temp",_])) then
      ["The backend has not allocated a temporary namespace."]
    else []
  | _ => []

/-- A successful guarded removal changes no catalog rows. For creation, the
fields identify the stored object and the verified handler or copy source. -/
structure Row where
  skipped : Bool
  kind : String
  name : String
  detail : String
  /-- Ordered simple-dictionary parameters or the resolved method bindings
  for language, parser and template declarations with nondefault handler sets. -/
  initOptions : List (Name × Name)

private def tsDictionary : List Name :=
  ["arabic_stem","armenian_stem","basque_stem","catalan_stem","danish_stem",
   "dutch_stem","english_stem","finnish_stem","french_stem","german_stem",
   "greek_stem","hindi_stem","hungarian_stem","indonesian_stem","irish_stem",
   "italian_stem","lithuanian_stem","nepali_stem","norwegian_stem","portuguese_stem",
   "romanian_stem","russian_stem","serbian_stem","simple","spanish_stem",
   "swedish_stem","tamil_stem","turkish_stem","yiddish_stem"]

private def tsConfig : List Name :=
  ["arabic","armenian","basque","catalan","danish",
   "dutch","english","finnish","french","german",
   "greek","hindi","hungarian","indonesian","irish",
   "italian","lithuanian","nepali","norwegian","portuguese",
   "romanian","russian","serbian","simple","spanish",
   "swedish","tamil","turkish","yiddish"]

def stockConfiguration (name : Name) : Bool := tsConfig.contains name

/-- Creation order of the Snowball dictionary/configuration pairs in initdb.
The simple configuration predates the language-specific pairs. -/
def stockLanguages : List Name := tsConfig.filter (· != "simple")

private def tsParser : List Name :=
  ["default"]

private def tsTemplate : List Name :=
  ["ispell","simple","snowball","synonym","thesaurus"]

private def conversion : List Name :=
  ["big5_to_euc_tw","big5_to_mic","big5_to_utf8","euc_cn_to_mic","euc_cn_to_utf8",
   "euc_jis_2004_to_shift_jis_2004","euc_jis_2004_to_utf8","euc_jp_to_mic","euc_jp_to_sjis","euc_jp_to_utf8",
   "euc_kr_to_mic","euc_kr_to_utf8","euc_tw_to_big5","euc_tw_to_mic","euc_tw_to_utf8",
   "gb18030_to_utf8","gbk_to_utf8","iso_8859_10_to_utf8","iso_8859_13_to_utf8","iso_8859_14_to_utf8",
   "iso_8859_15_to_utf8","iso_8859_16_to_utf8","iso_8859_1_to_mic","iso_8859_1_to_utf8","iso_8859_2_to_mic",
   "iso_8859_2_to_utf8","iso_8859_2_to_windows_1250","iso_8859_3_to_mic","iso_8859_3_to_utf8","iso_8859_4_to_mic",
   "iso_8859_4_to_utf8","iso_8859_5_to_koi8_r","iso_8859_5_to_mic","iso_8859_5_to_utf8","iso_8859_5_to_windows_1251",
   "iso_8859_5_to_windows_866","iso_8859_6_to_utf8","iso_8859_7_to_utf8","iso_8859_8_to_utf8","iso_8859_9_to_utf8",
   "johab_to_utf8","koi8_r_to_iso_8859_5","koi8_r_to_mic","koi8_r_to_utf8","koi8_r_to_windows_1251",
   "koi8_r_to_windows_866","koi8_u_to_utf8","mic_to_big5","mic_to_euc_cn","mic_to_euc_jp",
   "mic_to_euc_kr","mic_to_euc_tw","mic_to_iso_8859_1","mic_to_iso_8859_2","mic_to_iso_8859_3",
   "mic_to_iso_8859_4","mic_to_iso_8859_5","mic_to_koi8_r","mic_to_sjis","mic_to_windows_1250",
   "mic_to_windows_1251","mic_to_windows_866","shift_jis_2004_to_euc_jis_2004","shift_jis_2004_to_utf8","sjis_to_euc_jp",
   "sjis_to_mic","sjis_to_utf8","uhc_to_utf8","utf8_to_big5","utf8_to_euc_cn",
   "utf8_to_euc_jis_2004","utf8_to_euc_jp","utf8_to_euc_kr","utf8_to_euc_tw","utf8_to_gb18030",
   "utf8_to_gbk","utf8_to_iso_8859_1","utf8_to_iso_8859_10","utf8_to_iso_8859_13","utf8_to_iso_8859_14",
   "utf8_to_iso_8859_15","utf8_to_iso_8859_16","utf8_to_iso_8859_2","utf8_to_iso_8859_3","utf8_to_iso_8859_4",
   "utf8_to_iso_8859_5","utf8_to_iso_8859_6","utf8_to_iso_8859_7","utf8_to_iso_8859_8","utf8_to_iso_8859_9",
   "utf8_to_johab","utf8_to_koi8_r","utf8_to_koi8_u","utf8_to_shift_jis_2004","utf8_to_sjis",
   "utf8_to_uhc","utf8_to_windows_1250","utf8_to_windows_1251","utf8_to_windows_1252","utf8_to_windows_1253",
   "utf8_to_windows_1254","utf8_to_windows_1255","utf8_to_windows_1256","utf8_to_windows_1257","utf8_to_windows_1258",
   "utf8_to_windows_866","utf8_to_windows_874","windows_1250_to_iso_8859_2","windows_1250_to_mic","windows_1250_to_utf8",
   "windows_1251_to_iso_8859_5","windows_1251_to_koi8_r","windows_1251_to_mic","windows_1251_to_utf8","windows_1251_to_windows_866",
   "windows_1252_to_utf8","windows_1253_to_utf8","windows_1254_to_utf8","windows_1255_to_utf8","windows_1256_to_utf8",
   "windows_1257_to_utf8","windows_1258_to_utf8","windows_866_to_iso_8859_5","windows_866_to_koi8_r","windows_866_to_mic",
   "windows_866_to_utf8","windows_866_to_windows_1251","windows_874_to_utf8"]

private def operatorNames : List Name :=
  ["!!","!~","!~*","!~~","!~~*",
   "#","##","#-","#>","#>>",
   "%","&","&&","&<","&<|",
   "&>","*","*<","*<=","*<>",
   "*=","*>","*>=","+","-",
   "->","->>","-|-","/","<",
   "<->","<<","<<=","<<|","<=",
   "<>","<@","<^","=",">",
   ">=",">>",">>=",">^","?",
   "?#","?&","?-","?-|","?|",
   "?||","@","@-@","@>","@?",
   "@@","@@@","^","^@","|",
   "|&>","|/","|>>","||","||/",
   "~","~*","~<=~","~<~","~=",
   "~>=~","~>~","~~","~~*"]

private def within (b : Bool) : Lookup Unit := unless b do throw .outside
private def checkName (n : Name) := within (TableNamespace.idOK n)
private def missing (code : String := "42704") : Lookup α := throw (.sql code)
private def path (s : Option Name) (n : Name) := s.toList ++ [n]

private def named (k : LabelNamedKind) (names : List Name) : Lookup Row := do
  unless k.dropScope? == some true do within (names.length == 1)
  let (ns,n) ← RoutineLookup.namespaceOf names
  let localOnly := ns == some "public"
  match k with
  | .schema => within (unknownSchema n); missing "3F000"
  | .language => within (!["plpgsql","sql","internal","c"].contains n)
  | .role => within (!roleNames.contains n)
  | .extension => within (n != "plpgsql")
  | .accessMethod => within (n != "heap" && !Operators.methods.contains n)
  | .tsDictionary => within (localOnly || !tsDictionary.contains n)
  | .tsConfig => within (localOnly || !tsConfig.contains n)
  | .tsParser => within (localOnly || !tsParser.contains n)
  | .tsTemplate => within (localOnly || !tsTemplate.contains n)
  | .conversion => within (localOnly || !conversion.contains n)
  | .collation => within (localOnly || !collationNames.contains n)
  | .fdw | .server | .statistics | .eventTrigger | .publication | .subscription => pure ()
  | _ => throw .outside
  missing

/-- The initial namespace must not already contain a target when using
an unqualified name to construct a fresh application object. -/
def freshName (k : LabelNamedKind) (n : Name) : Bool :=
  match named k [n] with
  | .error (.sql code) => code == "42704" || code == "3F000"
  | _ => false

private def typeTarget (t : DataType) : RoutineTargetType := .named ⟨t,false,false,[]⟩
private def typeOid (t : RoutineTargetType) := RoutineLookup.inputOid ⟨none,.unspecified,t⟩
private def typePath (p : List Name) : Lookup Row := do
  let (ns,n) ← RoutineLookup.namespaceOf p
  within (ns == some "public" || !catalogNames.contains n)
  missing

private def routine (p : List Name) (args : Option (List RoutineTargetArg)) : Lookup Row := do
  RoutineLookup.missing ⟨p,args,[]⟩
  missing "42883"

private def legacyRoutine (p : List Name) (args ordered : Option (List RenameArgument)) : Lookup Row :=
  routine p ((args.map (· ++ ordered.getD [])).map fun xs => xs.map fun a =>
    ⟨a.name,a.mode,typeTarget a.type⟩)

private def relation (p : List Name) (systemDenied := false) : Lookup Row := do
  let (ns,n) ← RoutineLookup.namespaceOf p
  if ns == some "public" || !relationNames.contains n then missing "42P01"
  if systemDenied && n == "pg_description" then missing "42501"
  throw .outside

private def operatorGroup (cls : Bool) (ref : OpMemberRef) (m : Name) : Lookup Row := do
  checkName m
  if m == "heap" then missing "55000"
  if !Operators.methods.contains m then missing
  let _ ← RoutineLookup.namespaceOf (path ref.schema ref.name)
  within (!Operators.present cls m ref)
  missing

/-- Exact pg_operator keys for integer scalar and array arguments. The
polymorphic array operators have their own OIDs as arguments. They cannot
satisfy a DROP by the signature of a particular array. -/
private def integerOperatorNames (left : Option Nat) (right : Nat) : Option (List Name) := do
  let arrays := [1005,1007,1016]
  let covered := fun n => [20,21,23].contains n || arrays.contains n
  guard (left.all covered && covered right)
  if left.any arrays.contains || arrays.contains right then return []
  let some l := left | return ["+","-","@","~"]
  return Operators.integerOperators.filter fun n =>
    if ["#","%","&","|"].contains n then l == right
    else if ["<<",">>"].contains n then right == 23
    else true

/-- LookupOperNameTypeNames uses InvalidOid for an absent operand under
IF EXISTS. An absent left type can still select a prefix operator. It
cannot suppress an error in the other operand's type modifier. -/
private def operand (guarded : Bool) (t : Option RoutineTargetType) : Lookup (Option Nat) := do
  match t.mapM typeOid with
  | .error (.sql code) =>
    if guarded && ["3F000","42704"].contains code then return none
    missing code
  | r => r

private def op (p : List Name) (left right : Option RoutineTargetType)
    (guarded := false) (dropping := false) : Lookup Row := do
  let lhs ← operand guarded left
  let rhs ← operand guarded right
  -- LookupOperName resolves operands before diagnosing an obsolete postfix
  -- spelling. With missing_ok even a postfix lookup returns no operator.
  -- DeconstructQualifiedName rejects an invalid qualification even
  -- when DROP IF EXISTS could mask an absent schema or operator.
  if p.all TableNamespace.idOK then
    if p.length > 3 then missing "42601"
    if let [db,_,_] := p then
      if db != "postgres" then missing "0A000"
  let some r := rhs | missing (if guarded then "42883" else "42601")
  -- An absent operator namespace yields an empty candidate list.
  let (ns,n) ← match RoutineLookup.namespaceOf p with
    | .error (.sql "3F000") => missing "42883"
    | result => result
  if dropping && ns != some "public" && n != "!=" then
    if lhs == some r && ((r == 701 && ["+","-"].contains n) ||
        (r == 700 && n == "+")) then missing "2BP01"
    if let some names := integerOperatorNames lhs r then
      missing (if names.contains n then "2BP01" else "42883")
  within (ns == some "public" || (n != "!=" && !operatorNames.contains n))
  missing "42883"

private def legacyOp (o : OperatorIdentity DataType) (guarded := false) (dropping := false) : Lookup Row :=
  op (path o.ref.schema o.ref.name) (o.left.map typeTarget) (o.right.map typeTarget) guarded dropping

/-- CREATE EVENT TRIGGER looks up an exact zero-input pg_proc signature.
A function callable with no arguments through defaults or variadics does
not satisfy that lookup. PostgreSQL 16 uses OID 3838 for event_trigger. -/
private def eventFunctions : List EventTriggerContract.Function :=
  FunctionInventory.signatures.filterMap fun f =>
    if f.inputs.isEmpty then some ⟨"pg_catalog",f.name,f.result == 3838⟩ else none

private def event (cmd : EventTriggerDDL) : Lookup Row := do
  let s : EventTriggerContract.State :=
    ⟨"sqlean_test",true,["pg_catalog","public"],schemas,eventFunctions,[]⟩
  match EventTriggerContract.transition s cmd with
  | .error .syntax => missing "42601"
  | .error .tag => missing "0A000"
  | .error .missing => missing
  | .error .resultType => missing "42P17"
  | .error .lookup | .error .absentFunction =>
    let .create _ _ _ fn := cmd | throw .outside
    routine fn (some [])
  | _ => throw .outside

private def owner : OwnerTarget → Lookup Row
  | .named k p => named k p
  | .typeName _ p => typePath p
  | .operatorGroup cls ref m => operatorGroup cls ref m
  | .operator o => legacyOp o
  | _ => throw .outside

/-- There is no large-object metadata immediately after initdb. NumericOnly
still has to be valid OID input before an absent-object error is justified.
Leave nondecimal scanner spellings and long float tokens to the full profile. -/
private def absentLargeObject (token : String) : Lookup Row := do
  let digits := if token.startsWith "-" then (token.drop 1).toString else token
  within (digits.toList.all Char.isDigit || (digits.length ≤ 18 &&
    digits.toList.all (fun c => c.isDigit || ['.','e','E','+','-'].contains c)))
  match largeObjectOidValue token with
  | .error code => missing code
  | .ok _ => missing

/-- Resolve the recipient before looking up the owned object. Existing
objects still require the full ownership and ACL transition. The access
profile handles absent recipients and unqualified, omitted signatures. -/
private def ownerLookup (cmd : AlterOwner) : Lookup Row := do
  match cmd.recipient with
  | .currentRole | .currentUser | .sessionUser => pure ()
  | .named n => within (roleNames.contains n)
  | .publicRole => throw .outside
  match cmd.target with
  | .routine _ id =>
    within (id.arguments.isSome || id.schema.isSome)
    routine (path id.schema id.name) (id.arguments.map fun ts =>
      ts.map fun t => ⟨none,.unspecified,typeTarget t⟩)
  | .largeObject oid => absentLargeObject (toString oid)
  | .writtenLargeObject token => absentLargeObject token
  | .named .. | .typeName .. | .operatorGroup .. => owner cmd.target
  | _ => throw .outside

private def objectRef (ref : ObjectReference) : Lookup Row := do
  if let some code := CatalogObjectContract.actionError (.comment ref none) then missing code
  match ref with
  | .named k p => named k p
  | .typeName _ t => let _ ← typeOid t; throw .outside
  | .transform t _ => let _ ← typeOid t; missing
  | .constraint true p _ => typePath p
  | .largeObject n => absentLargeObject n
  | .operatorGroup cls r m => operatorGroup cls r m
  | .operator o => legacyOp o
  | .writtenOperator o => op o.path o.left o.right
  | .routine _ p ds os => legacyRoutine p ds os
  | .writtenRoutine _ p ds none => routine p ds
  | _ => throw .outside

private def renameObject (cmd : RenameCommand) : Lookup Row := do
  if let some code := RenameContract.actionError cmd then missing code
  let .rename target fresh := cmd | throw .outside
  checkName fresh
  match target with
  | .catalog t => owner t
  | .routine _ p ds os => legacyRoutine p ds os
  | .writtenRoutine _ p ds none => routine p ds
  | .attached _ false p _ => relation p true
  | .typeMember true p .. => typePath p
  | .typeMember false p .. => relation p
  | _ => throw .outside

private def alterObject (cmd : AlterObject) : Lookup Row := do
  match cmd.target with
  | .routine _ i => routine (path i.schema i.name) (i.arguments.map fun ts => ts.map fun t => ⟨none,.unspecified,typeTarget t⟩)
  | .trigger _ t => within t.database.isNone; relation (path t.schema t.name)
  | .relation kind t false =>
    within t.database.isNone
    relation (path t.schema t.name) (kind == .table)
  | _ => throw .outside

private def removal (guarded : Bool) (lookup : Lookup Row) : Lookup Row :=
  match lookup with
  | .error (.sql code) =>
    if guarded && ["42704","42883","3F000"].contains code then .ok ⟨true,"absent","","",[]⟩
    else .error (.sql code)
  | _ => .error .outside

theorem removal_success_requires_guard {g : Bool} {x : Lookup Row} {r : Row}
    (h : removal g x = .ok r) : g = true ∧ r.skipped = true := by
  unfold removal at h
  split at h
  · split at h
    · rename_i test
      cases h
      exact ⟨(Bool.and_eq_true _ _).mp test |>.1,rfl⟩
    · cases h
  · cases h

/-- Resolve the entire target list before checking dependency pins. A later
missing type can therefore preempt an earlier pin. The DOMAIN kind check,
in contrast, occurs during each lookup. IF EXISTS masks only absence. -/
private def removeTypes (guarded domain : Bool) (targets : List RoutineTargetType) : Lookup Row := do
  within (!targets.isEmpty)
  let mut pinned := false
  for t in targets do
    match typeOid t with
    | .error .outside => throw .outside
    | .error (.sql code) =>
      unless guarded && ["3F000","42704"].contains code do missing code
    | .ok oid =>
      if domain then missing "42809"
      within (0 < oid && oid < 12000)
      pinned := true
  if pinned then missing "2BP01"
  removal guarded (missing "42704")

/-- PostgreSQL looks up every address before deleting anything. A pinned
first target cannot mask a subsequent lookup error. A guarded success
therefore requires every target to be missing. -/
private def removeSignatures (guarded : Bool) (targets : List α) (lookup : α → Lookup Row) : Lookup Row := do
  within (!targets.isEmpty)
  let mut pinned := false
  for target in targets do
    match lookup target with
    | .error (.sql "2BP01") => pinned := true
    | other => discard <| removal guarded other
  if pinned then missing "2BP01"
  removal guarded (missing "42883")

private def aggregateAddress (p : List Name) (args : List RoutineTargetArg) : Lookup Row := do
  -- DROP uses the stored signature, without polymorphic instantiation.
  -- count(*) and count("any") have distinct pinned pg_proc rows.
  if p == ["count"] || p == ["pg_catalog","count"] then
    if args.isEmpty then missing "2BP01"
    if let [arg] := args then
      if arg.mode == .unspecified || arg.mode == .input then
        let oid ← RoutineLookup.inputOid arg
        missing (if oid == 2276 then "2BP01" else "42883")
  routine p (some args)

private def orderedAddress (a : WrittenAggregateIdentity) : Lookup Row := do
  let some ordered := a.ordered | return ← aggregateAddress a.path a.direct
  -- A named argument and an explicit IN mode do not change the type OID.
  -- Direct and aggregated VARIADIC arguments of the same array type
  -- contribute a single identity argument. Never infer an existing
  -- aggregate from a missing-schema judgment.
  let [arg] := ordered | throw .outside
  within (a.path.length == 2 && a.path.head?.any unknownSchema)
  if a.direct.isEmpty then
    within ((arg.mode == .input || arg.mode == .unspecified) && (← RoutineLookup.inputOid arg) == 23)
  else
    let [direct] := a.direct | throw .outside
    within (arg.mode == .variadic && direct.mode == .variadic &&
      (← RoutineLookup.inputOid arg) == 1007 && (← RoutineLookup.inputOid direct) == 1007)
  aggregateAddress a.path [arg]


/-- Resolve an omitted DROP identity against the complete routine name
before checking extension or system dependencies. A missing target later
in the list can still preempt a dependency error. -/
private def routineDrop (cmd : RoutineRemoval) : Lookup Row := do
  within (cmd.kind == .function && !cmd.cascade)
  let mut required := false
  for target in cmd.first :: cmd.rest do
    within target.indirection.isEmpty
    let key := match target.path with
      | [n] | ["pg_catalog",n] => some n
      | _ => none
    if key == some "count" && target.arguments.isNone then missing "42725"
    let absPinned ← if key == some "abs" then do
        let some args := target.arguments | missing "42725"
        within (args.all (fun a => a.mode == .input || a.mode == .unspecified))
        let ids ← args.mapM RoutineLookup.inputOid
        if (RoutineLookup.absOid ids).isNone && !cmd.ifExists then missing "42883"
        pure (RoutineLookup.absOid ids).isSome
      else pure false
    if absPinned || (key.any (["random","now","plpgsql_call_handler"].contains ·) && target.arguments.all List.isEmpty) then
      required := true
    else within (cmd.ifExists && RoutineLookup.skippable target)
  if required then missing "2BP01"
  throw .outside

/-- Pinned named objects cannot be removed even under IF EXISTS. The
type of a system relation also has an internal dependency on that relation.
Exclude multiple targets, since name lookup precedes dependency traversal. -/
private def protectedName (cmd : ObjectRemoval) : Bool := Id.run do
  match cmd.targets with
  | .named k [p] =>
    let n ← match p with
      | [n] | ["pg_catalog",n] => pure n
      | _ => return false
    return match k with
      | .collation => ["C","POSIX","default"].contains n
      | .tsDictionary => n == "simple" || (!cmd.cascade && tsDictionary.contains n)
      | .conversion => conversion.contains n
      | _ => false
  | .types false [.named t] =>
    let .named ns n := t.base.name | return false
    return !t.setOf && !t.arrayKeyword && t.bounds.isEmpty && t.base.modifiers.isEmpty &&
      ns.all (· == "pg_catalog") && relationNames.contains n && catalogNames.contains n
  | _ => return false

/-- A schema ACL records its grantee and grantor separately. On ownership
transfer both occurrences of the former owner are rewritten. -/
structure Grant where
  grantee : Option Name
  grantor : Name
  privilege : Name

private def publicRights (owner : Name) : List Grant :=
  [⟨some owner,owner,"create"⟩,⟨some owner,owner,"usage"⟩,⟨none,owner,"usage"⟩]

inductive Change where
  | owner (target : SecurityLabelContract.Address) (before after : Name)
      (beforeAcl afterAcl : Option (List Grant))
  | typeOwner (target companion : SecurityLabelContract.Address) (before after : Name)
  | addMember (extensionOid : Nat) (target : SecurityLabelContract.Address)
  | dropCollation (schema name : Name) (encoding : Int)
  | dropExtension (name : Name) (oid : Nat) (members : List SecurityLabelContract.Address)
  | cast (row : ConversionContract.CastRow)

def Change.unchanged : Change → Bool
  | .owner _ before after _ _ => before == after
  | _ => false

/-- The projected catalog effect can be empty only for a transfer to
the existing owner. Companion arrays, extension memberships and DROP
always have an observable change in the certified initial state. -/
theorem unchanged_owner {c : Change} (h : c.unchanged = true) :
    ∃ target owner a b, c = .owner target owner owner a b := by
  cases c with
  | owner target old new a b =>
    have heq : old = new := by simpa [Change.unchanged] using h
    subst new
    exact ⟨target,old,a,b,rfl⟩
  | _ => simp [Change.unchanged] at h

def changeConditions := conditions ++
  ["The bootstrap actor owns the stock catalog objects. The public schema belongs to pg_database_owner with the initial CREATE and USAGE privileges and PUBLIC USAGE.",
   "The pg_catalog abs overloads, integer_ops families, pinned scalar type layouts and plpgsql extension membership match the PostgreSQL 16.15 initdb inventory. No outside dependencies exist on the extension.",
   "Predefined named roles exist. A transferred ordinary base type keeps its array companion under the same owner. No stock ICU collation has a dependent object."]

private def actor := "sqlean_test"

/-- The complete numeric family of abs overloads in the stock system. -/
private def absRoutine (f : ConversionFunction) : Option Nat := do
  guard (f.name == "abs" && f.schema.all (· == "pg_catalog"))
  let some [arg] := f.arguments | none
  let oid ← (typeOid (typeTarget arg)).toOption
  RoutineLookup.absOid [oid]

/-- Exact stock scalar layouts. This projection does not inspect pg_cast. -/
def endpoint (t : RoutineTargetType) : Option ConversionContract.TypeEntry := do
  let .named ref := t | none
  guard (!ref.setOf && !ref.arrayKeyword && ref.bounds.isEmpty)
  let oid ← (typeOid t).toOption
  let (n,arrayOid,len,byValue,alignment) ← match oid with
    | 23 => some ("int4",1007,(4 : Int),true,"i")
    | 25 => some ("text",1009,-1,false,"i")
    | 1082 => some ("date",1182,4,true,"i")
    | 1083 => some ("time",1183,8,true,"d")
    | 1114 => some ("timestamp",1115,8,true,"d")
    | 1184 => some ("timestamptz",1185,8,true,"d")
    | 1186 => some ("interval",1187,16,false,"d")
    | 1266 => some ("timetz",1270,12,false,"d")
    | 1700 => some ("numeric",1231,-1,false,"i")
    | 2205 => some ("regclass",2210,4,true,"i")
    | 2206 => some ("regtype",2211,4,true,"i")
    | 2950 => some ("uuid",2951,16,false,"c")
    | _ => none
  return ⟨oid,"pg_catalog",n,"b",true,true,true,true,some arrayOid,false,len,byValue,alignment⟩

/-- A cast between distinct stock scalar types with an unoccupied address.
Both endpoints are pinned, hence no pg_depend edges to those types.
WITHOUT FUNCTION additionally requires matching physical layouts. -/
private def stockCast (cmd : ConversionDDL) : Option Change := do
  let .createCast x y method ctx := cmd | none
  let a ← endpoint x
  let b ← endpoint y
  guard (a.oid != b.oid && (Descriptions.castOid? a.oid b.oid).isNone)
  let code ← match method with
    | .inout => some "i"
    | .binary => do
      guard (ConversionContract.binaryCompatible a b)
      pure "b"
    | _ => none
  return .cast (ConversionContract.newCast a b code ctx none)

private def stockOwner (cmd : AlterOwner) : Option Change := do
  let recipient ← match cmd.recipient with
    | .currentRole | .currentUser | .sessionUser => some actor
    | .named n => do guard (roleNames.contains n); pure n
    | _ => none
  if let .named .schema ["public"] := cmd.target then
    return .owner ⟨"pg_namespace",2200,0⟩ "pg_database_owner" recipient
      (some (publicRights "pg_database_owner")) (some (publicRights recipient))
  if let .typeName false p := cmd.target then
    let (ns,n) ← (RoutineLookup.namespaceOf p).toOption
    guard (ns.all (· == "pg_catalog"))
    let row ← endpoint (typeTarget ⟨.named ns n,[]⟩)
    let address : SecurityLabelContract.Address := ⟨"pg_type",row.oid,0⟩
    if recipient == actor then return .owner address actor recipient none none
    return .typeOwner address ⟨"pg_type",← row.arrayOid,0⟩ actor recipient
  let address : SecurityLabelContract.Address ← match cmd.target with
    | .named .language [n] => do
      let oid ← [("internal",12),("c",13),("sql",14),("plpgsql",13666)].lookup n
      pure ⟨"pg_language",oid,0⟩
    | .operatorGroup false ref method => do
      guard (ref.name == "integer_ops" && ref.schema.all (· == "pg_catalog"))
      let oid ← [("btree",1976),("hash",1977)].lookup method
      pure ⟨"pg_opfamily",oid,0⟩
    | .routine .function f => pure ⟨"pg_proc",← absRoutine f,0⟩
    | _ => none
  return .owner address actor recipient none none

/-- The extension addition records one extension dependency for the
selected object. Array types belonging to a base type do not receive
a second direct dependency. Existing members are outside this rule. -/
private def addMember (target : ObjectReference) : Option Change := do
  guard ((CatalogObjectContract.actionError (.extensionMember "plpgsql" true target)).isNone)
  match target with
  | .routine .function p (some [a]) none =>
    let (ns,n) ← (RoutineLookup.namespaceOf p).toOption
    guard (a.mode == .input || a.mode == .unspecified)
    let oid ← absRoutine {name := n, schema := ns, arguments := some [a.type]}
    return .addMember 13662 ⟨"pg_proc",oid,0⟩
  | .typeName false t =>
    let row ← endpoint t
    return .addMember 13662 ⟨"pg_type",row.oid,0⟩
  | _ => none

def change : Advanced.Statement → Option Change
  | .objectOwner cmd => stockOwner cmd
  | .conversionDDL cmd => stockCast cmd
  | .catalogObject (.extensionMember "plpgsql" true target) => addMember target
  | .objectRemoval ⟨.named .collation [p],_,_⟩ => do
    let (ns,n) ← (RoutineLookup.namespaceOf p).toOption
    guard (ns.all (· == "pg_catalog") && n.endsWith "-x-icu" && collationNames.contains n)
    return .dropCollation "pg_catalog" n (-1)
  | .objectRemoval ⟨.extensions ["plpgsql"],_,_⟩ =>
    some (.dropExtension "plpgsql" 13662 [⟨"pg_language",13666,0⟩,⟨"pg_proc",13663,0⟩,
      ⟨"pg_proc",13664,0⟩,⟨"pg_proc",13665,0⟩])
  | _ => none

def change? (stmt : Advanced.Statement) : Option {r // change stmt = some r} :=
  match change stmt with
  | some r => some ⟨r,rfl⟩
  | none => none

private def removeObject (cmd : ObjectRemoval) : Lookup Row := do
  if protectedName cmd then missing "2BP01"
  match cmd.targets with
  | .types domain targets => removeTypes cmd.ifExists domain targets
  | .named .conversion targets =>
    removeSignatures cmd.ifExists targets fun p => do
      if protectedName ⟨.named .conversion [p],cmd.ifExists,cmd.cascade⟩ then missing "2BP01"
      named .conversion p
  | .named k (p :: rest) =>
    within (!cmd.ifExists || rest.isEmpty)
    removal cmd.ifExists (named k p)
  | .attached kind ["pg_description"] _ =>
    within (kind == .trigger || kind == .rule)
    removal cmd.ifExists (missing "42704")
  | _ => throw .outside

private def operatorObject : WrittenOperatorObjectDDL → Lookup Row
  | .dropOperators g _ targets => removeSignatures g targets (fun o => legacyOp o g true)
  | .dropOperatorDefinitions g _ targets => removeSignatures g targets (fun o => op o.path o.left o.right g true)
  | .dropAggregates g _ targets => removeSignatures g targets fun a =>
    let args := (a.direct ++ a.ordered.getD []).map fun t => RoutineTargetArg.mk none .unspecified (typeTarget t)
    aggregateAddress (path a.ref.schema a.ref.name) args
  | .dropAggregateDefinitions g _ targets => removeSignatures g targets orderedAddress
  | .alter o attrs => do
    -- The binary bitwise operator exists. Attribute names are compared
    -- literally before resolving a selectivity estimator function.
    if o.ref.name == "&" && o.ref.schema.all (· == "pg_catalog") then
      let left ← o.left.mapM (fun t => typeOid (typeTarget t))
      let right ← o.right.mapM (fun t => typeOid (typeTarget t))
      if left == some 1560 && right == some 1560 &&
          attrs.head?.any (fun a => !["restrict","join"].contains a.name &&
            ["restrict","join"].contains a.name.toLower) then missing "42601"
    legacyOp o
  | .alterDefinition cmd => op cmd.target.path cmd.target.left cmd.target.right

private def castTarget (a b : RoutineTargetType) : Lookup Row := do
  let src ← typeOid a
  let dst ← typeOid b
  -- The dedicated IntegerCasts transition also constructs the
  -- successor for guarded integer/array identity casts. Preserve it.
  within (!([23,1007].contains src && [23,1007].contains dst))
  let some oid := Descriptions.castOid? src dst | missing "42704"
  -- The bootstrap user can address the cast. Dependency deletion
  -- still fails for a pinned pg_cast entry, even with IF EXISTS or
  -- CASCADE. Only a missing address can discharge the guarded DROP.
  within (oid > 0 && oid < 12000)
  missing "2BP01"

private def transformFunction (fn : RoutineTarget) (name : Name) : Lookup Unit := do
  within (fn.indirection.isEmpty && (fn.path == [name] || fn.path == ["pg_catalog",name]))
  let some [arg] := fn.arguments | throw .outside
  within (arg.name.isNone && arg.mode == .unspecified && (← RoutineLookup.inputOid arg) == 2281)

private def conversions : ConversionDDL → Lookup Row
  | .dropCast g a b _ => removal g (castTarget a b)
  | .dropTransform g t _ _ => removal g (do let _ ← typeOid t; missing "42704")
  | .createTransform _ t lang fr toFn => do
    -- CREATE TRANSFORM rejects a pseudo-type before looking up the
    -- language. Use the resolved OID, including array companions.
    let oid ← typeOid t
    if creationTypes.any (fun ty => ty.oid == oid && !ty.ordinary) then missing "42809"
    if let ("sql",some fromFn,some target) := (lang,fr,toFn) then
      within (oid == 23)
      transformFunction fromFn "prsd_lextype"
      transformFunction target "int4recv"
      return ⟨false,"transform","int4","sql",[]⟩
    named .language [lang]
  | .createCast a b method _ => do
    let _ ← typeOid a
    let _ ← typeOid b
    if method == .binary then
      -- Unlike WITH INOUT, WITHOUT FUNCTION must preserve physical
      -- representation. Reuse the exact endpoint layouts of stockCast.
      let some x := endpoint a | throw .outside
      let some y := endpoint b | throw .outside
      within (x.oid != y.oid && (Descriptions.castOid? x.oid y.oid).isNone &&
        !ConversionContract.binaryCompatible x y)
      missing "42P17"
    let .function fn := method | throw .outside
    RoutineLookup.missing fn
    missing "42883"

private def publicName (p : List Name) : Lookup Name := do
  if let [ns,_] := p then within (ns != "pg_temp")
  let (ns,n) ← RoutineLookup.namespaceOf p
  within (ns.all (· == "public"))
  return n

/-- Establish only absence here. A present spelling leaves signature,
result type, permissions, and any execution prerequisites to the caller. -/
private def handlerName (fn : ConstraintRef) : Lookup Unit := do
  if let some database := fn.database then
    checkName database
    if database != "postgres" then missing "0A000"
  let (ns,n) ← RoutineLookup.namespaceOf (path fn.schema fn.name)
  if ns == some "public" || !routineNames.contains n then missing "42883"

private def handler : HandlerDDL → Lookup Row
  | .accessMethod table n fn => do
    checkName n
    within (!Operators.methods.contains n && n != "heap")
    handlerName fn
    if fn.name == "int4in" then missing "42883"
    within (["bthandler","gisthandler","heap_tableam_handler"].contains fn.name)
    if table != (fn.name == "heap_tableam_handler") then missing "42809"
    return ⟨false,if table then "table" else "index",n,fn.name,[]⟩
  | .language _ trusted n call inlineFn validator => do
    checkName n
    -- Look up the call handler before any optional inline handler or
    -- validator. CREATE OR REPLACE does not bypass this dependency.
    handlerName call
    -- int4in(cstring) cannot be called as a zero-argument language handler.
    if call.name == "int4in" then missing "42883"
    if call.name == "version" then missing "42809"
    within (call.name == "plpgsql_call_handler")
    let mut options := if trusted then [("trusted","true")] else []
    if let some inlineHandler := inlineFn then
      handlerName inlineHandler
      within (inlineHandler.name == "plpgsql_inline_handler")
      options := options ++ [("inline",inlineHandler.name)]
    if let some fn := validator then
      handlerName fn
      within (fn.name == "plpgsql_validator")
      options := options ++ [("validator",fn.name)]
    -- With a fresh name, OR REPLACE inserts the same row as CREATE.
    within (!["internal","c","plpgsql","sql"].contains n)
    return ⟨false,"language",n,call.name,options⟩
  | .conversion preferred ref a b fn => do
    within ref.database.isNone
    let n ← publicName (path ref.schema ref.name)
    let some (src,_) := PostgresEncoding.resolve a | missing "42704"
    let some (dst,_) := PostgresEncoding.resolve b | missing "42704"
    if src == 0 || dst == 0 then missing "42P17"
    handlerName fn
    -- The built-in procedures enforce their encoding pairs at creation.
    let (fromId,toId) ← match fn.name with
      | "iso8859_1_to_utf8" => pure (8,6)
      | "utf8_to_iso8859_1" => pure (6,8)
      | _ => throw .outside
    -- check_encoding_conversion_args rejects a mismatch during the
    -- server's empty-input probe, before a conversion can be registered.
    if src != fromId || dst != toId then missing "XX000"
    return ⟨false,if preferred then "default-conversion" else "conversion",n,fn.name,[]⟩

/-- A class creation first resolves the destination namespace, then the
access method. ALTER first resolves the method, then the existing family.
Neither operation reaches member processing when the method is absent. -/
private def writtenFamily (cmd : OperatorFamilyDefinition) : Lookup Row := do
  checkName cmd.method
  let creating := cmd.change matches .createClass .. | .createFamily
  if creating then
    let _ ← publicName cmd.name
  else
    within (cmd.change matches .add _ | .remove _)
  if cmd.method == "heap" then missing "55000"
  if !Operators.methods.contains cmd.method then missing
  within (!creating)
  let (ns,n) ← RoutineLookup.namespaceOf cmd.name
  operatorGroup false ⟨ns,n⟩ cmd.method

private def optionPath (o : DefinitionOption) : Lookup (List Name) := do
  match o.value with
  | some (.name ns) => return ns
  | some (.keyword n) | some (.string n) => return [n]
  | _ => throw .outside

/-- A summary of flag encodings in the pinned stock dictionaries.
The numbered Hunspell affix file requires decimal flags. The long-flag
sample uses AF aliases, so every entry must refer to one alias index. -/
private inductive Flags where
  | letters | alias | numeric
  deriving BEq

private def sampleFlags : Name → Option Flags
  | "ispell_sample" => some .letters
  | "hunspell_sample_long" => some .alias
  | "hunspell_sample_num" => some .numeric
  | _ => none

private def initializeIspell (opts : List (Name × Name)) : Lookup Unit := do
  -- The simple template's accept parameter is unknown to dispell_init;
  -- this failure precedes any dictionary file access.
  if let [("accept",_)] := opts then missing "22023"
  -- The dictionary is opened as its option is processed, before
  -- dispell_init checks the presence of a matching affix file.
  if let [("dictfile",file)] := opts then
    if TableNamespace.idOK file && file.toList.all (fun c => c.isLower || c == '_') &&
        (sampleFlags file).isNone then missing "F0000"
  within (opts.length == 2 && (opts.map (fun x => x.1.toLower)).Nodup &&
    opts.all (fun x => ["dictfile","afffile"].contains x.1.toLower))
  if opts.any (fun x => x.1 != x.1.toLower) then missing "22023"
  let some dict := opts.lookup "dictfile" | throw .outside
  let some aff := opts.lookup "afffile" | throw .outside
  let some flags := sampleFlags dict | throw .outside
  match aff with
  | "ispell_sample" | "hunspell_sample" => return ()
  | "hunspell_sample_long" => unless flags == .alias do missing "F0000"
  | "hunspell_sample_num" => if flags == .letters then missing "F0000"
  | _ => throw .outside

private def dictionary (n : Name) (opts : List DefinitionOption) : Lookup Row := do
  let ([tmpl],rest) := opts.partition (·.name == "template") | throw .outside
  let kind ← match ← optionPath tmpl with
    | [k] | ["pg_catalog",k] => pure k
    | _ => throw .outside
  let params ← rest.mapM fun o => do
    let [v] ← optionPath o | throw .outside
    pure (o.name,v)
  match kind with
  | "ispell" => initializeIspell params
  | "synonym" => within (params == [("synonyms","synonym_sample")])
  | "thesaurus" =>
    within (params.length == 2 && params.lookup "dictfile" == some "thesaurus_sample" &&
      params.lookup "dictionary" == some "english_stem")
  | _ => throw .outside
  return ⟨false,"dictionary",n,kind,params⟩

/-- Complete initial pg_proc overloads for the default parser and the
simple dictionary, and lower/upper(text/range/multirange). The transition checks both argument and return OIDs. -/
def searchFunctions : List BaseTypeContract.Routine :=
  [fn 3717 "prsd_start" [2281,23] 2281, fn 3718 "prsd_nexttoken" [2281,2281,2281] 2281,
   fn 3719 "prsd_end" [2281] 2278, fn 3720 "prsd_headline" [2281,2281,3615] 2281,
   fn 3721 "prsd_lextype" [2281] 2281, fn 3725 "dsimple_init" [2281] 2281,
   fn 3726 "dsimple_lexize" [2281,2281,2281,2281] 2281,
   fn 870 "lower" [25] 25, fn 3848 "lower" [3831] 2283, fn 4235 "lower" [4537] 2283,
   fn 871 "upper" [25] 25, fn 3849 "upper" [3831] 2283, fn 4236 "upper" [4537] 2283]
where
  fn (oid : Nat) (n : Name) (args : List Nat) (result : Nat) : BaseTypeContract.Routine :=
    ⟨oid,"pg_catalog",n,args,result,"f"⟩

private def namedOption (o : DefinitionOption) : Lookup (List Name) := do
  within (o.value.any (· matches .name _ | .keyword _))
  let .ok p := BaseTypeContract.qnames o | throw .outside
  within (p.all TableNamespace.idOK && (p.length == 1 ||
    (p.length == 2 && p.head?.any (fun s => s == "pg_catalog" || s == "public" || unknownSchema s))))
  return p

private def stopLists : List Name :=
  ["danish","dutch","english","finnish","french",
   "german","hungarian","italian","nepali","norwegian",
   "portuguese","russian","spanish","swedish","turkish"]

def stockStopLists : List Name := stopLists

private def verifiedStops : List Name := ["english","french","italian"]

/-- Usable stop lists require both an installed name and independent file evidence.
An unrepresented installed template is never confused with an absent one. -/
private def simpleTemplate (opts : List DefinitionOption) : Lookup Name := do
  let ([template],params) := opts.partition (·.name == "template") | throw .outside
  let templatePath ← namedOption template
  let some k := templatePath.getLast? | throw .outside
  if let ([stop],rest) := params.partition (·.name == "stopwords") then
    -- A missing list with zero or one well-formed ACCEPT reaches
    -- readstoplist irrespective of the relative order of these options.
    if (templatePath == ["simple"] || templatePath == ["pg_catalog","simple"]) &&
        (rest.isEmpty || (rest.length == 1 && rest.all (fun p =>
          p.name == "accept" && p.value.isSome && (BaseTypeContract.asBoolean p).isOk))) then
      let .ok file := BaseTypeContract.text stop | throw .outside
      if TableNamespace.idOK file && !stopLists.contains file &&
          file.toList.all (fun c => c.isLower || c == '_') then missing "F0000"
  within (k == "simple" || !tsTemplate.contains k)
  let mut accept := false
  for o in params do
    within (o.value.any (· matches .keyword _ | .name [_] | .string _ | .numeric _))
    if o.name == "stopwords" then within ((BaseTypeContract.text o).toOption.any verifiedStops.contains)
    if o.name == "accept" then
      if accept then within ((BaseTypeContract.asBoolean o).isOk)
      accept := true
  return k

/-- Integer scanner tokens carry a value, while strings keep their
spelling. This matters for both defGetBoolean and stored dictinitoption.
Other numeric spellings require the corresponding scanner rule. -/
private def normalizeAccept (o : DefinitionOption) : Lookup DefinitionOption := do
  if o.name == "accept" then
    if let some (.numeric raw) := o.value then
      within (!raw.isEmpty && raw.length ≤ 10 && raw.toList.all Char.isDigit)
      let some val := raw.toNat? | throw .outside
      within (val ≤ 2147483647)
      return {o with value := some (.numeric (toString val))}
  return o

private def searchTransition (original : SearchDefinition) (n : Name) : Lookup Row := do
  let c ← if original.kind == .dictionary then do
      pure {original with options := ← original.options.mapM normalizeAccept}
    else pure original
  let mut closed := [n,"simple"]
  let mut functions := searchFunctions.map (·.name)
  match c.kind with
  | .template | .parser =>
    if let first :: _ := c.options then
      if (SearchDefinitionContract.methodSignature c.kind first.name).isSome then
        if let some (.name ["pg_temp",key]) := first.value then
          checkName key
          missing "3F000"
    for o in c.options do
      if (SearchDefinitionContract.methodSignature c.kind o.name).isSome then
        let name ← match o.value with
          | some (.name ["information_schema",f]) => do
            checkName f
            within (!routineNames.contains f)
            pure ["information_schema",f]
          | _ => namedOption o
        let some k := name.getLast? | throw .outside
        within (functions.contains k || !routineNames.contains k)
        functions := k :: functions
  | .dictionary => closed := (← simpleTemplate c.options) :: closed
  | .configuration => throw .outside
  let state : SearchDefinitionContract.State :=
    { names := ⟨"postgres","sqlean_test",true,schemas,schemas,["public"],["pg_catalog","public"],some "public"⟩
      closedNames := closed, closedFunctions := functions, functions := searchFunctions
      rows := [{oid := 3727, schema := "pg_catalog", name := "simple", kind := .template,
                methods := [("init",3725),("lexize",3726)]}]
      stopLists := verifiedStops, thesauri := [], fresh := [16384] }
  within (SearchDefinitionContract.legal state)
  match SearchDefinitionContract.apply state c with
  | .error (.sql code) => missing code
  | .error (.outside _) => throw .outside
  | .ok after =>
    within (SearchDefinitionContract.legal after)
    let some r := after.rows.getLast? | throw .outside
    within (r.schema == "public" && r.name == n && r.kind == c.kind)
    if c.kind == .dictionary then
      within (r.parent == some 3727)
      return ⟨false,"dictionary",n,"simple",r.options.map fun o => (o.key,o.value)⟩
    let methods ← r.methods.mapM fun (key,oid) => do
      let some f := searchFunctions.find? (·.oid == oid) | throw .outside
      pure (key,f.name)
    if c.kind == .template then
      let some lexize := methods.lookup "lexize" | throw .outside
      return ⟨false,"template",n,lexize,if methods.length == 1 then [] else methods⟩
    -- Keep the existing compact identity for the four default handlers.
    if methods == [("start","prsd_start"),("gettoken","prsd_nexttoken"),
        ("end","prsd_end"),("lextypes","prsd_lextype")] then
      return ⟨false,"parser",n,"default",[]⟩
    return ⟨false,"parser",n,"methods",methods⟩

/-- PARSER and COPY conflict after both referenced objects have resolved
in written order. Neither the mapping list nor a new OID is needed. -/
private def configurationPair (os : List DefinitionOption) : Lookup Row := do
  within (os.length == 2 && os.any (·.name == "copy") && os.any (·.name == "parser"))
  for o in os do
    let (ns,k) ← RoutineLookup.namespaceOf (← namedOption o)
    let available := if o.name == "copy" then tsConfig else tsParser
    if ns == some "public" || !available.contains k then missing
  missing "42601"

private def search (c : SearchDefinition) : Lookup Row := do
  let n ← publicName c.name
  match c.kind with
  | .parser | .template => searchTransition c n
  | .dictionary =>
    match dictionary n c.options with
    | .error .outside => searchTransition c n
    | other => other
  | .configuration =>
    if let [o] := c.options then
      if o.name == "copy" then
        let p ← optionPath o
        let (s,ref) ← RoutineLookup.namespaceOf p
        if s == some "public" || !tsConfig.contains ref then missing "42704"
        return ⟨false,"configuration",n,ref,[]⟩
      if o.name == "parser" then
        let p ← optionPath o
        if o.value.any (· matches .name _ | .keyword _) && (p == ["default"] || p == ["pg_catalog","default"]) then
          -- A parser reference alone creates an empty mapping list.
          return ⟨false,"configuration-parser",n,"default",[]⟩
        return ← named .tsParser p
    configurationPair c.options

private def collate (c : CreateCollation) : Lookup Row := do
  let n ← publicName c.name
  match c.source with
  | .copy p =>
    let (ns,s) ← RoutineLookup.namespaceOf p
    if ns != some "public" then
      if s == "default" then missing "42P17"
      if s == "C" || s == "POSIX" then return ⟨false,"collation",n,s,[]⟩
    named .collation p
  | .options opts =>
    within (!(opts.any fun o => o.name == "from") || opts.length > 1)
    let state : CollationDefinitionContract.State :=
      ⟨⟨"postgres","sqlean_test",true,schemas,schemas,schemas,["pg_catalog","public"],some "public"⟩,"UTF8",[],[],[],[]⟩
    match CollationDefinitionContract.options state opts with
    | .error (.sql code) => missing code
    | .ok loc =>
      let some x := loc.collate | throw .outside
      within (loc.provider == "c" && loc.ctype == some x && loc.version.isNone && (x == "C" || x == "POSIX"))
      return ⟨false,"collation",n,x,[]⟩
    | _ => throw .outside

private def evaluateCommand : Advanced.Statement → Lookup Row
  | .dropRoutine cmd => routineDrop cmd.asRemoval
  | .routineRemoval cmd => routineDrop cmd
  | .objectOwner cmd => ownerLookup cmd
  | .objectRename cmd => renameObject cmd
  | .objectRemoval cmd => removeObject cmd
  | .writtenOpFamily cmd => writtenFamily cmd
  | .schemaMove cmd => match cmd.target with
    | .catalog (.operator o) => do
      let left ← o.left.mapM (fun t => typeOid (typeTarget t))
      let right ← o.right.mapM (fun t => typeOid (typeTarget t))
      if left == some 23 && right == some 23 && o.ref.schema.all (· == "pg_catalog") &&
          o.ref.name != "!=" && !Operators.integerOperators.contains o.ref.name then missing "42883"
      legacyOp o
    | .typePath _ p => typePath p
    | .catalog ref => objectRef ref
  | .catalogObject cmd => do
    if let some code := CatalogObjectContract.actionError cmd then missing code
    match cmd with
    | .comment (ref@(.typeName _ (.named t))) _ =>
      if let .named (some "information_schema") n := t.base.name then
        within (TableNamespace.idOK n && !informationSchemaNames.contains n &&
          t.base.modifiers.isEmpty && !t.setOf && !t.arrayKeyword && t.bounds.isEmpty)
        missing "42704"
      objectRef ref
    | .comment ref _ => objectRef ref
    | .extensionMember "plpgsql" _ ref =>
      within (ref matches .typeName .. | .routine .. | .writtenRoutine ..)
      objectRef ref
    | .extensionMember n .. => named .extension [n]
  | .commentOn cmd => match cmd.kind with
    | .schema => named .schema cmd.path
    | .role => named .role cmd.path
    | _ => throw .outside
  | .alterObject cmd => alterObject cmd
  | .operatorObject cmd => operatorObject cmd
  | .eventTrigger cmd => event cmd
  | .conversionDDL cmd => conversions cmd
  | .handlerDDL cmd => handler cmd
  | .statistics (.createSources target _ [] elements [.relation rel a cols none]) => do
    -- Opening the source precedes its alias list and expression analysis,
    -- including for ONLY and explicit descendant references.
    within (target.length ≤ 2 && target.all TableNamespace.idOK && !elements.isEmpty &&
      a.all TableNamespace.idOK && cols.all TableNamespace.idOK &&
      rel.schema.all TableNamespace.idOK && TableNamespace.idOK rel.name)
    -- Preserve the existing simple-source object alteration certificate.
    within (rel.schema.isSome || rel.database.isSome || a.isSome || !cols.isEmpty ||
      target.length > 1 || elements.any (· matches .expression _))
    if let some db := rel.database then
      checkName db
      if db != "postgres" then missing "0A000"
    relation (path rel.schema rel.name)
  | .statistics (.create target _ [] [.column a,.column b] (.table source none [] ns)) => do
    within ((target.length == 1 || (target.length == 2 && target.head? == some "pg_temp")) &&
      target.all TableNamespace.idOK)
    let fields ← match source with
      | "pg_class" => pure ["oid","relname","relnamespace","relkind","relpages"]
      | "pg_type" => pure ["oid","typname"]
      | _ => throw .outside
    within (ns.all (· == "pg_catalog") && a != b && [a,b].all fields.contains)
    missing "42501"
  | .searchDefinition cmd => search cmd
  | .textSearch (.dictionary t _) => do
    within t.database.isNone
    named .tsDictionary (path t.schema t.name)
  | .textSearch (.configuration t _) => do
    within t.database.isNone
    -- ALTER CONFIGURATION resolves its target with missing_ok. Unlike the
    -- dictionary lookup above it diagnoses the whole missing configuration,
    -- even when the schema part of its name could not be resolved.
    if t.schema.any (fun n => unknownSchema n || n == "pg_temp") then
      within ((path t.schema t.name).all TableNamespace.idOK)
      missing "42704"
    named .tsConfig (path t.schema t.name)
  | .createCollation cmd => collate cmd
  | .refreshCollation t => do
    within t.database.isNone
    if t.schema.all (· == "pg_catalog") then
      let versions := [("en_US","2.39"),("en-x-icu","153.121")]
      if let some v := versions.lookup t.name then return ⟨false,"refresh",t.name,v,[]⟩
    named .collation (path t.schema t.name)
  | _ => throw .outside

def evaluate (stmt : Advanced.Statement) : Option (Except String Row) :=
  match evaluateCommand stmt with
  | .ok row => some (.ok row)
  | .error (.sql code) => some (.error code)
  | .error .outside => none

end SQLean.InitialCatalog.Objects
