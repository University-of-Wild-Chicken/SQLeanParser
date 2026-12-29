import SQLean.ConversionContract.Spec
import SQLean.InitialCatalog.Query
import SQLean.ExtensionContract.Spec
import SQLean.LibraryLoadContract.Checker

/-! Package facts for the pinned Ubuntu 16.15 installation. The stock control
files below have a single direct install script followed by a linear update
path to the default version. Each nonempty prefix was checked independently
in a fresh database. Script completion is an installation assumption, not
an assertion that extension SQL is empty or safe on another host. -/
namespace SQLean.InitialCatalog.Stock
open Advanced
open ConversionContract (Lookup)

private structure Control where
  name : Name
  path : List String
  fixedSchema : Option Name
  relocatable : Bool
  requires : List Name
  comment : String

private def controls : List Control :=
  [⟨"adminpack",["1.0","1.1","2.0","2.1"],some "pg_catalog",false,[],
    "administrative functions for PostgreSQL"⟩,
   ⟨"amcheck",["1.0","1.1","1.2","1.3"],none,true,[],
    "functions for verifying relation integrity"⟩,
   ⟨"bloom",["1.0"],none,true,[],
    "bloom access method - signature file based index"⟩,
   ⟨"btree_gin",["1.0","1.1","1.2","1.3"],none,true,[],
    "support for indexing common datatypes in GIN"⟩,
   ⟨"btree_gist",["1.2","1.3","1.4","1.5","1.6","1.7"],none,true,[],
    "support for indexing common datatypes in GiST"⟩,
   ⟨"citext",["1.4","1.5","1.6"],none,true,[],
    "data type for case-insensitive character strings"⟩,
   ⟨"cube",["1.2","1.3","1.4","1.5"],none,true,[],
    "data type for multidimensional cubes"⟩,
   ⟨"dblink",["1.2"],none,true,[],
    "connect to other PostgreSQL databases from within a database"⟩,
   ⟨"dict_int",["1.0"],none,true,[],
    "text search dictionary template for integers"⟩,
   ⟨"dict_xsyn",["1.0"],none,true,[],
    "text search dictionary template for extended synonym processing"⟩,
   ⟨"earthdistance",["1.1","1.2"],none,true,["cube"],
    "calculate great-circle distances on the surface of the Earth"⟩,
   ⟨"file_fdw",["1.0"],none,true,[],
    "foreign-data wrapper for flat file access"⟩,
   ⟨"fuzzystrmatch",["1.1","1.2"],none,true,[],
    "determine similarities and distance between strings"⟩,
   ⟨"hstore",["1.4","1.5","1.6","1.7","1.8"],none,true,[],
    "data type for storing sets of (key, value) pairs"⟩,
   ⟨"hstore_plpython3u",["1.0"],none,true,["hstore","plpython3u"],
    "transform between hstore and plpython3u"⟩,
   ⟨"intarray",["1.2","1.3","1.4","1.5"],none,true,[],
    "functions, operators, and index support for 1-D arrays of integers"⟩,
   ⟨"isn",["1.1","1.2"],none,true,[],
    "data types for international product numbering standards"⟩,
   ⟨"lo",["1.1"],none,true,[],
    "Large Object maintenance"⟩,
   ⟨"ltree",["1.1","1.2"],none,true,[],
    "data type for hierarchical tree-like structures"⟩,
   ⟨"pageinspect",["1.5","1.6","1.7","1.8","1.9","1.10","1.11","1.12"],none,true,[],
    "inspect the contents of database pages at a low level"⟩,
   ⟨"pg_buffercache",["1.2","1.3","1.4"],none,true,[],
    "examine the shared buffer cache"⟩,
   ⟨"pg_freespacemap",["1.1","1.2"],none,true,[],
    "examine the free space map (FSM)"⟩,
   ⟨"pg_prewarm",["1.1","1.2"],none,true,[],
    "prewarm relation data"⟩,
   ⟨"pg_stat_statements",["1.4","1.5","1.6","1.7","1.8","1.9","1.10"],none,true,[],
    "track planning and execution statistics of all SQL statements executed"⟩,
   ⟨"pg_surgery",["1.0"],none,true,[],
    "extension to perform surgery on a damaged relation"⟩,
   ⟨"pg_trgm",["1.3","1.4","1.5","1.6"],none,true,[],
    "text similarity measurement and index searching based on trigrams"⟩,
   ⟨"pg_visibility",["1.1","1.2"],none,true,[],
    "examine the visibility map (VM) and page-level visibility info"⟩,
   ⟨"pg_walinspect",["1.0","1.1"],none,true,[],
    "functions to inspect contents of PostgreSQL Write-Ahead Log"⟩,
   ⟨"pgcrypto",["1.3"],none,true,[],
    "cryptographic functions"⟩,
   ⟨"pgstattuple",["1.4","1.5"],none,true,[],
    "show tuple-level statistics"⟩,
   ⟨"plpython3u",["1.0"],some "pg_catalog",false,[],
    "PL/Python3U untrusted procedural language"⟩,
   ⟨"postgres_fdw",["1.0","1.1"],none,true,[],
    "foreign-data wrapper for remote PostgreSQL servers"⟩,
   ⟨"seg",["1.1","1.2","1.3","1.4"],none,true,[],
    "data type for representing line segments or floating-point intervals"⟩,
   ⟨"tablefunc",["1.0"],none,true,[],
    "functions that manipulate whole tables, including crosstab"⟩,
   ⟨"tsm_system_rows",["1.0"],none,true,[],
    "TABLESAMPLE method which accepts number of rows as a limit"⟩,
   ⟨"unaccent",["1.1"],none,true,[],
    "text search dictionary that removes accents"⟩,
   ⟨"uuid-ossp",["1.1"],none,true,[],
    "generate universally unique identifiers (UUIDs)"⟩,
   ⟨"xml2",["1.1"],none,false,[],
    "XPath querying and XSLT"⟩]

private def lookup (name : Name) : Lookup Control := do
  let some p := controls.find? (·.name == name) | throw .outside
  return p

/-- Reviewed install and direct update chain. Absence here means the
control is unmodeled, independently of the installed package inventory. -/
def versionPath? (name : Name) : Option (List String) :=
  (lookup name).toOption.map (·.path)

private def install (p : Control) (version schema : String) : ExtensionContract.Installed :=
  ⟨p.name,"sqlean_test",schema,version,p.relocatable,p.requires,some p.comment,[]⟩

/-- The only nonempty prerequisite lists in these controls terminate at
leaves. Resolve them in declaration order with their own default versions. -/
def create (name : Name) (options : List ExtensionOption) :
    Lookup (List ExtensionContract.Installed) := do
  let p ← lookup name
  let some v := (ExtensionContract.versions options).head? <|> p.path.getLast? | throw .outside
  unless v.utf8ByteSize < 64 && v.toList.all (fun c => c.toNat < 128) do throw .outside
  unless ExtensionContract.filePart v && p.path.contains v do throw (.sql "22023")
  let requested := (ExtensionContract.schemas options).head?
  let cascade := options.contains .cascade
  if let some ns := requested then
    unless TableNamespace.idOK ns do throw .outside
    if unknownSchema ns then throw (.sql "3F000")
    if p.fixedSchema.any (· != ns) && !cascade then throw (.sql "0A000")
  let schema := (p.fixedSchema <|> requested).getD "public"
  unless schema == "public" || p.fixedSchema == some schema ||
    (name == "cube" && schema == "pg_catalog" && v == "1.5") ||
    (name == "pg_prewarm" && schema == "information_schema" && v == "1.2") do throw .outside
  let mut added := []
  for dep in p.requires do
    unless cascade do throw (.sql "42704")
    let leaf ← lookup dep
    unless leaf.requires.isEmpty do throw .outside
    let some version := leaf.path.getLast? | throw .outside
    added := added ++ [install leaf version (leaf.fixedSchema.getD "public")]
  return added ++ [install p v schema]

private def spellings (name : String) :=
  [name,name ++ ".so","$libdir/" ++ name,"$libdir/" ++ name ++ ".so"]

private def loader : LibraryLoadContract.State := {
  superuser := true
  libraries := ["plpgsql","auto_explain","passwordcheck","pgcrypto","pg_trgm"].map fun n =>
    ⟨n ++ ".so",spellings n,true⟩
  absent := ["test_oat_hooks","test_rls_hooks"].flatMap spellings
  loaded := []
}

/-- The stock shared objects, separate from the small subset with
verified initialization semantics. Never infer absence from a missing
initialization contract. The pinned host has no plugins subdirectory. -/
def stockModules : List String :=
  ["_int","adminpack","amcheck","auth_delay","auto_explain",
   "autoinc","basebackup_to_shell","basic_archive","bloom","btree_gin",
   "btree_gist","citext","cube","cyrillic_and_mic","dblink",
   "dict_int","dict_snowball","dict_xsyn","earthdistance","euc2004_sjis2004",
   "euc_cn_and_mic","euc_jp_and_sjis","euc_kr_and_mic","euc_tw_and_big5","file_fdw",
   "fuzzystrmatch","hstore","hstore_plpython3","insert_username","isn",
   "jsonb_plpython3","latin2_and_win1250","latin_and_mic","libpqwalreceiver","llvmjit",
   "lo","ltree","ltree_plpython3","moddatetime","old_snapshot",
   "pageinspect","passwordcheck","pg_buffercache","pg_freespacemap","pg_prewarm",
   "pg_stat_statements","pg_surgery","pg_trgm","pg_visibility","pg_walinspect",
   "pgcrypto","pgoutput","pgrowlocks","pgstattuple","pgxml",
   "plpgsql","plpython3","postgres_fdw","refint","seg",
   "sepgsql","sslinfo","tablefunc","tcn","test_decoding",
   "tsm_system_rows","tsm_system_time","unaccent","utf8_and_big5","utf8_and_cyrillic",
   "utf8_and_euc2004","utf8_and_euc_cn","utf8_and_euc_jp","utf8_and_euc_kr","utf8_and_euc_tw",
   "utf8_and_gb18030","utf8_and_gbk","utf8_and_iso8859","utf8_and_iso8859_1","utf8_and_johab",
   "utf8_and_sjis","utf8_and_sjis2004","utf8_and_uhc","utf8_and_win","uuid-ossp"]

private def component (p : String) :=
  !p.isEmpty && p.utf8ByteSize ≤ 100 && p.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

private def absentModule (filename : String) : Bool := Id.run do
  let leaf := fun (s : String) => if s.endsWith ".so" then (s.dropEnd 3).toString else s
  match filename.splitOn "/" with
  | [n] | ["$libdir",n] =>
    let stem := leaf n
    return component stem && !stockModules.contains stem && !["bitcode","pgxs"].contains stem
  | "$libdir" :: "plugins" :: path =>
    return !path.isEmpty && path.length ≤ 6 && path.all (fun s => component (leaf s))
  | ["","unverified",n] | ["","other",n] => return component (leaf n)
  | _ => return false

def load (filename : String) : Lookup String := do
  -- This stock module rejects backend-local initialization before
  -- its hooks can run. The session is outside server preload processing.
  if (spellings "sepgsql").contains filename then throw (.sql "55000")
  -- Only slash-bearing requests go through the macro expander.
  if filename.startsWith "$" && filename.contains '/' && !filename.startsWith "$libdir/" then
    throw (.sql "42602")
  if loader.absent.contains filename || absentModule filename then throw (.sql "58P01")
  let .ok checked := LibraryLoadContract.check (some loader) filename 1 | throw .outside
  let [identity] := checked.after.loaded | throw .outside
  return identity

end SQLean.InitialCatalog.Stock
