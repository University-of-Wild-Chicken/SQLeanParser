import SQLean.InitialCatalog.Objects
import SQLean.SearchDefinitionContract.Checker

/-! Independent CREATEs in an initialized UTF8 database. Unqualified
targets are created in public. A template called snowball thus leaves
the pg_catalog template and its handler identities untouched. -/
namespace SQLean.InitialCatalog.SnowballCreate
open Advanced SearchDefinitionContract
open Lean (Json toJson)

private def handlers : List BaseTypeContract.Routine :=
  [⟨13251,"pg_catalog","dsnowball_init",[2281],2281,"f"⟩,
   ⟨13252,"pg_catalog","dsnowball_lexize",[2281,2281,2281,2281],2281,"f"⟩]

private def templateRow : Row :=
  {oid := 13253, schema := "pg_catalog", name := "snowball", kind := .template,
   methods := [("init",13251),("lexize",13252)]}

/-- Porter is selectable in the library but has no separate initial
dictionary. Module lookup folds ASCII case, while dictionary storage
preserves the spelling supplied by defGetString. -/
def language (s : String) : Bool :=
  s.toList.all (·.toNat < 128) && ("porter" :: Objects.stockLanguages).contains s.toLower

def stopList (s : String) : Bool := s.isEmpty || Objects.stockStopLists.contains s

private def path? (o : DefinitionOption) : Option (List Name) := do
  let p ← (BaseTypeContract.qnames o).toOption
  guard (p.all BaseTypeContract.exact)
  match p with
  | [_] => return p
  | [ns,_] | ["postgres",ns,_] =>
    guard (ns == "pg_catalog" || ns == "public" || unknownSchema ns)
    return p
  | _ => none

private def methodTarget (o : DefinitionOption) : Option Name := do
  (← path? o).getLast?

/-- Only the named handler overloads and template visible on this path
are needed. Missing overloads require a closed name in the stock catalog. -/
def inventory (cmd : SearchDefinition) : State :=
  let fs := handlers ++ Objects.searchFunctions
  let absent := (cmd.options.filterMap methodTarget).filter (!routineNames.contains ·)
  {names := ⟨"postgres","sqlean_test",true,schemas,schemas,["public"],["pg_catalog","public"],some "public"⟩
   closedNames := ["snowball"], closedFunctions := fs.map (·.name) ++ absent
   functions := fs, rows := [templateRow], stopLists := Objects.stockStopLists,
   thesauri := [], fresh := [16384]}

private def relevant (cmd : SearchDefinition) : Bool :=
  match cmd.kind with
  | .template => cmd.options.any fun o =>
      (methodTarget o).any fun n => handlers.any (·.name == n)
  | .dictionary => cmd.options.any fun o =>
      o.name == "template" && methodTarget o == some "snowball"
  | _ => false

private def parameter (o : DefinitionOption) : Result String := do
  match o.value with
  | some (.name [n]) => covered (BaseTypeContract.exact n) "untruncated dictionary option"
  | some (.string _) | some (.keyword _) | some .noneKeyword | none => pure ()
  | _ => throw (.outside "simple dictionary option")
  let v ← BaseTypeContract.text o
  covered (v.utf8ByteSize ≤ 63 && !v.toList.contains '\x00' && v.toList.all (·.toNat < 128))
    "short ASCII Snowball parameter"
  return v

/-- The first failing parameter wins. In particular, a missing stop list
can precede a missing stemmer or even a missing Language option. -/
def initializeOptions (options : List DefinitionOption) : Result (List OptionValue) := do
  let mut seenLanguage := false
  let mut seenStop := false
  let mut values := []
  for o in options do
    let value ← match o.name with
      | "language" => do
        need (!seenLanguage) "22023"
        let v ← parameter o
        need (language v) "42704"
        pure v
      | "stopwords" => do
        need (!seenStop) "22023"
        let v ← parameter o
        need (v.toList.all fun c => c.isLower || c.isDigit || c == '_') "22023"
        need (stopList v) "F0000"
        pure v
      | _ => throw (.sql "22023")
    seenLanguage := seenLanguage || o.name == "language"
    seenStop := seenStop || o.name == "stopwords"
    values := OptionValue.mk o.name value false :: values
  need seenLanguage "22023"
  return values.reverse

/-- A successful initialization has a single loaded stemmer and at most
one usable stop list. The constructor preserves source order. -/
inductive Initialized : List OptionValue → Prop where
  | only (lang : language l = true) :
      Initialized [⟨"language",l,false⟩]
  | first (lang : language l = true) (file : stopList f = true) :
      Initialized [⟨"language",l,false⟩,⟨"stopwords",f,false⟩]
  | last (file : stopList f = true) (lang : language l = true) :
      Initialized [⟨"stopwords",f,false⟩,⟨"language",l,false⟩]

private def initialized? : (xs : List OptionValue) → Option (PLift (Initialized xs))
  | [⟨"language",l,false⟩] =>
    if h : language l then some ⟨.only h⟩ else none
  | [⟨"language",l,false⟩,⟨"stopwords",f,false⟩] =>
    if h : language l then if e : stopList f then some ⟨.first h e⟩ else none else none
  | [⟨"stopwords",f,false⟩,⟨"language",l,false⟩] =>
    if e : stopList f then if h : language l then some ⟨.last e h⟩ else none else none
  | _ => none

/-- Validate the namespace and each referenced template or method before
allocating a fresh row. All template references resolve before the
dictionary handler processes the remaining options in order. -/
def register (cmd : SearchDefinition) : Result Row := do
  covered (relevant cmd) "Snowball declaration"
  let s := inventory cmd
  let (ns,n) ← CollationDefinitionContract.creation s.names cmd.name
  covered (ns == "public") "empty creation namespace"
  let fresh : Row := {oid := 16384, schema := ns, name := n, kind := cmd.kind}
  match cmd.kind with
  | .template =>
    need s.names.superuser "42501"
    covered (cmd.options.all fun o => (methodSignature .template o.name).isNone ||
      (path? o).isSome || o.value.isNone) "exact method references"
    return {fresh with methods := ← methods s .template cmd.options}
  | .dictionary =>
    let (refs,opts) := cmd.options.partition (·.name == "template")
    need (!refs.isEmpty) "42P17"
    for o in refs do
      let some p := path? o | throw (.outside "exact template reference")
      covered (p.getLast? == some "snowball") "stock Snowball template"
      let t ← lookup s .template p
      covered (t == templateRow) "stock handler identities"
    return {fresh with
      owner := some s.names.actor
      parent := some templateRow.oid
      options := ← initializeOptions opts}
  | _ => throw (.outside "template or dictionary")

def install (cmd : SearchDefinition) (r : Row) : State :=
  let s := inventory cmd
  {s with rows := s.rows ++ [r], fresh := []}

structure Registration (cmd : SearchDefinition) (r : Row) : Prop where
  selected : register cmd = .ok r
  fresh : r.oid ∈ (inventory cmd).fresh
  publicTarget : r.schema = "public"
  sameKind : r.kind = cmd.kind
  ready : r.kind = .dictionary → Initialized r.options
  output : legal (install cmd r) = true

theorem unique (a : Registration cmd r) (b : Registration cmd r') : r = r' :=
  Except.ok.inj (a.selected.symm.trans b.selected)

theorem failure_excludes (error : register cmd = .error (.sql code))
    (accepted : Registration cmd r) : False := by
  rw [accepted.selected] at error
  contradiction

inductive Certificate (cmd : SearchDefinition) where
  | success (input : legal (inventory cmd) = true) (row : Row) (step : Registration cmd row)
  | failure (input : legal (inventory cmd) = true) (code : String)
      (issue : register cmd = .error (.sql code))

private def evidence (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def check? (cmd : SearchDefinition) : Option (Certificate cmd) := do
  guard (relevant cmd && cmd.name.all BaseTypeContract.exact &&
    (cmd.name.length == 1 || (cmd.name.length == 2 && cmd.name.head? == some "public")))
  let ⟨input⟩ ← evidence (legal (inventory cmd) = true)
  match h : register cmd with
  | .error (.sql code) => return .failure input code h
  | .error (.outside _) => none
  | .ok r =>
    let ⟨fresh⟩ ← evidence (r.oid ∈ (inventory cmd).fresh)
    let ⟨ns⟩ ← evidence (r.schema = "public")
    let ⟨kind⟩ ← evidence (r.kind = cmd.kind)
    let ⟨output⟩ ← evidence (legal (install cmd r) = true)
    if dict : r.kind = .dictionary then
      let ⟨proof⟩ ← initialized? r.options
      return .success input r ⟨h,fresh,ns,kind,fun _ => proof,output⟩
    else
      return .success input r ⟨h,fresh,ns,kind,fun e => False.elim (dict e),output⟩

def Certificate.issue : Certificate cmd → Option String
  | .success .. => none
  | .failure _ code _ => some code

def Certificate.json (c : Certificate cmd) : Json :=
  let row := match c with
    | .success _ r _ => some r
    | .failure .. => none
  Json.mkObj [("schema",toJson "public"),("row",toJson row),("sqlstate",toJson c.issue)]

def Certificate.conditions (_ : Certificate cmd) : List String :=
  ["Independent creation in fresh PostgreSQL 16.15 UTF8 database postgres by bootstrap superuser sqlean_test. Public is empty, and pg_catalog precedes public in lookups. No concurrent changes, hooks or resource failures.",
   "The stock Snowball template 13253 uses handlers 13251 and 13252. The installed UTF8 modules are the 28 initial languages and Porter. The 15 stock stop lists are readable with no added files. OID 16384 denotes a fresh allocation."]

end SQLean.InitialCatalog.SnowballCreate
