import SQLean.InitialCatalog.Objects
import SQLean.SearchDefinitionContract.Prerequisites
import SQLean.TextSearchContract.Prerequisites
import SQLean.TextSearchContract.Checker

/-! A compact search path is an explicit hypothesis. CREATE starts with an
empty destination namespace. ALTER starts with the described dictionary or
configuration. Explicit caller inventories go through their usual checkers. -/
namespace SQLean.SearchDefinitionContract.Bindings
open Advanced
open Lean (Json toJson)

def conditions := [
  "Independent PostgreSQL 16.15 UTF8 command as sqlean_test in postgres. Effective path pg_catalog, public. No event triggers or concurrent changes.",
  "CREATE uses stock handlers, templates, default parser, English and simple mappings and the pinned tsearch_data samples. The target user schema exists and is empty. OID 16384 represents a fresh allocation.",
  "ALTER uses the displayed owned target and dictionary identities. Configuration token types come from the default parser. Extension dictionaries start with the unmodified dict_int or dict_xsyn 1.0 options and xsyn_sample.rules is installed."]

structure Result where
  issue : Option String
  json : Json

private def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return Prerequisites.compact source && obj.get? "tables" == some (.arr #[])

/-- In token-number order as reported by the default parser's LEXTYPES callback. -/
def tokens := ["asciiword","word","numword","email","url","host","sfloat","version",
  "hword_numpart","hword_part","hword_asciipart","blank","tag","protocol","numhword",
  "asciihword","hword","url_path","file","float","int","uint","entity"]

private def mapping (english : Bool) : List (Nat × Nat × Nat) :=
  (List.range tokens.length).filterMap fun i =>
    let t := i+1
    if [12,13,14,23].contains t then none
    else some (t,1,if english && [1,2,10,11,16,17].contains t then 13266 else 3765)

private def initialRows : List Row :=
  [{oid := 3722, schema := "pg_catalog", name := "default", kind := .parser},
   {oid := 3727, schema := "pg_catalog", name := "simple", kind := .template,
    methods := [("init",3725),("lexize",3726)]},
   {oid := 3748, schema := "pg_catalog", name := "simple", kind := .configuration,
    parent := some 3722, mapping := mapping false},
   {oid := 13267, schema := "pg_catalog", name := "english", kind := .configuration,
    parent := some 3722, mapping := mapping true}]

private def inventory (ns name : Name) (refs : List Name) : State :=
  let path := ["pg_catalog","public"]
  let spaces := (ns :: path).eraseDups
  let fs := InitialCatalog.Objects.searchFunctions
  { names := ⟨"postgres","sqlean_test",true,spaces,spaces,["public",ns].eraseDups,path,some "public"⟩
    closedNames := (name :: refs).eraseDups, closedFunctions := fs.map (·.name)
    functions := fs, rows := initialRows, stopLists := ["english","italian","french"]
    thesauri := [], fresh := [16384] }

/-- Foreign templates with sample files have a separate initializer. Retain
its success and the exact ordered parameter list in the registration. -/
private def sample (cmd : SearchDefinition) (ns n : Name) : Option Result := do
  let r ← InitialCatalog.Objects.evaluate (.searchDefinition {cmd with name := [n]})
  let result ← match r with
    | .error code => pure (some code,none)
    | .ok row => do
      guard (row.kind == "dictionary" && ["ispell","synonym","thesaurus"].contains row.detail)
      let entry : Row := {oid := 16384, schema := ns, name := n, kind := .dictionary
                          owner := some "sqlean_test", parent := some (match row.detail with
                            | "ispell" => 3733 | "synonym" => 3730 | _ => 3742)
                          options := row.initOptions.map fun (k,v) => ⟨k,v,false⟩}
      pure (none,some entry)
  return ⟨result.1,Json.mkObj [("schema",toJson ns),("row",toJson result.2),("sqlstate",toJson result.1)]⟩

def create? (source : String) (cmd : SearchDefinition) : Option Result := do
  guard (compact source)
  let (ns,n) ← match cmd.name with
    | [n] => some ("public",n)
    | [ns,n] => some (ns,n)
    | _ => none
  guard (BaseTypeContract.exact ns && BaseTypeContract.exact n && !ns.startsWith "pg_" &&
    ns != "information_schema")
  if cmd.kind == .dictionary then
    guard ((cmd.options.filter (·.name == "template")).length == 1)
  let mut refs := []
  for o in cmd.options do
    guard (o.value.any (· matches .name _ | .keyword _ | .string _))
    if (cmd.kind == .dictionary && o.name == "template") || cmd.kind == .configuration then
      let .ok p := BaseTypeContract.qnames o | none
      guard (p.length == 1 || (p.length == 2 && ["pg_catalog","public",ns].contains p.head!))
      let some k := p.getLast? | none
      guard (p.all BaseTypeContract.exact)
      let localOnly := p.length == 2 && p.head! != "pg_catalog"
      if cmd.kind == .dictionary && !localOnly && k != "simple" then
        guard (["ispell","synonym","thesaurus"].contains k)
        return ← sample cmd ns n
      if cmd.kind == .configuration && o.name == "copy" && !localOnly then
        guard (!InitialCatalog.Objects.stockConfiguration k || ["english","simple"].contains k)
      refs := k :: refs
  let s := inventory ns n refs
  let (issue,row) ← match check (some s) cmd 1024 with
    | .ok cert => some (none,cert.after.rows.getLast?)
    | .error (.invalid d) => do
      guard (d.code.startsWith "postgresql.")
      pure (some (d.code.dropPrefix "postgresql.").toString,none)
    | _ => none
  return ⟨issue,Json.mkObj [("schema",toJson ns),("row",toJson row),("sqlstate",toJson issue)]⟩

private def helpers := ["ispell","hunspell","hunspell_long","hunspell_num","synonym","thesaurus"]

/-- Exercise REPLACE with a real ordered chain of distinct user dictionaries.
All other mappings are those of pg_catalog.english. -/
private def configuration (name : Name) : TextSearchContract.State :=
  let dictionaries : List TextSearchContract.Dictionary :=
    [⟨("pg_catalog","simple"),true,.simple,[]⟩,⟨("pg_catalog","english_stem"),true,.other,[]⟩] ++
      helpers.map (fun n => ⟨("public",n),true,.simple,[]⟩)
  let rows := (mapping true).map fun (t,_,oid) =>
    let word := tokens[t-1]!
    let ds := if word == "hword_part" then (helpers.take 3).map ("public",·)
      else [("pg_catalog",if oid == 3765 then "simple" else "english_stem")]
    (word,ds)
  ⟨"postgres",["pg_catalog","public"],["pg_catalog","public"],dictionaries,
    [⟨("public",name),true,tokens,rows⟩],[],[]⟩

private def boolean : MaintenanceValue → Bool
  | .integer n => n == 1 || n == 0
  | .text t => ["on","off","true","false"].contains t.toLower
  | _ => false

private def maxLength : MaintenanceValue → Option Bool
  | .integer n => do
    guard (-2147483648 ≤ n && n ≤ 2147483647)
    return n > 0
  | .numeric s => do
    -- The extension accepts the leading decimal integer; the catalog
    -- still preserves the scanner's full numeric spelling.
    let [w,f] := s.splitOn "." | none
    guard (!w.isEmpty && !f.isEmpty && s.length ≤ 9 && (w ++ f).toList.all Char.isDigit)
    return (← w.toNat?) > 0
  | _ => none

private abbrev Options := List (Name × MaintenanceValue)

/-- The two extension dictionaries have an empty initial option list.
Only bounded single assignments and complete xsyn rule sets are covered. -/
private def initializeExtension (n : Name) (opts : Options) : Option Bool := do
  match n,opts with
  | "intdict",[("maxlen",v)] => maxLength v
  | "intdict",[(k,v)] =>
    guard (["absval","rejectlong"].contains k && boolean v)
    return true
  | "xsyn",os =>
    let keys := ["keeporig","matchorig","keepsynonyms","matchsynonyms"]
    guard ((os.map Prod.fst).Nodup && os.length == 5 && os.lookup "rules" == some (.text "xsyn_sample"))
    guard (keys.all (fun k => (os.lookup k).any boolean))
    return true
  | _,_ => none

private inductive Initialization (name : Name) (opts : Options) : Option String → Options → Prop where
  | success (ok : initializeExtension name opts = some true) : Initialization name opts none opts
  | failure (bad : initializeExtension name opts = some false) : Initialization name opts (some "22023") []

private theorem preservesOptions {name opts issue after} (h : Initialization name opts issue after) :
    (issue = none ∧ after = opts) ∨ (issue = some "22023" ∧ after = []) := by
  cases h <;> simp

private def extension (name : Name) (opts : Options) : Option Result := do
  let result : {x : Option String × Options // Initialization name opts x.1 x.2} ←
    match h : initializeExtension name opts with
    | some true => some ⟨(none,opts),.success h⟩
    | some false => some ⟨(some "22023",[]),.failure h⟩
    | none => none
  let (issue,after) := result.val
  return ⟨issue,Json.mkObj [("dictionary",toJson name),("sqlstate",toJson issue),
    ("before",toJson ([] : Options)),("after",toJson after)]⟩

private def editState (cmd : TextSearchEdit) : Option TextSearchContract.State := do
  match cmd with
  | .dictionary _ changes =>
    let [("casesensitive",v)] := changes | none
    guard (boolean v || v == .integer 2)
    return ⟨"postgres",["pg_catalog","public"],["pg_catalog","public"],
      [⟨("public","synonym"),true,.synonym,[("synonyms",.text "synonym_sample")]⟩],[],[],["synonym_sample"]⟩
  | .configuration r edit =>
    guard (!InitialCatalog.Objects.stockConfiguration r.name)
    let refs := match edit with
      | .assign _ _ ds => ds
      | .replace _ a b => [a,b]
      | .drop .. => []
    guard (refs.all (fun p => p.database.isNone && p.schema.all (["public","pg_catalog"].contains ·) &&
      (helpers ++ ["simple","english_stem"]).contains p.name))
    return configuration r.name

def edit? (source : String) (cmd : TextSearchEdit) : Option Result := do
  guard (compact source)
  let r := match cmd with | .configuration r _ | .dictionary r _ => r
  guard (r.schema.all (· == "public") && r.database.isNone && BaseTypeContract.exact r.name)
  if let .dictionary _ changes := cmd then
    if r.name != "synonym" then return ← extension r.name changes
  let s ← editState cmd
  let (issue,after) ← match TextSearchContract.check (some s) cmd 1024 with
    | .ok cert => some (none,cert.after)
    | .error (.invalid d) => do
      guard (d.code.startsWith "postgresql.")
      pure (some (d.code.dropPrefix "postgresql.").toString,s)
    | _ => none
  return ⟨issue,Json.mkObj [("sqlstate",toJson issue),("before",toJson s),("after",toJson after)]⟩

end SQLean.SearchDefinitionContract.Bindings
