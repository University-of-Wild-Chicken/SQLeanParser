import SQLean.SelectContract.Spec
import SQLean.IndexContract.Lookup

/-! Conditional analysis of closed expression lists using installed PostgreSQL
extensions. The effect is a descriptor plus a list of exact lookup obligations,
not a promise that the caller installed any extension or can execute it. -/
namespace SQLean.SelectContract.FunctionProjection
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-function-projection-v0.1"

def conditions := [
  "Use stock PostgreSQL 16.15 UTF8 with pg_catalog then public on the search path. Listed extensions and their dependencies are installed in public with their standard types, casts, operators and dictionaries.",
  "Each listed lookup must uniquely select the given ordinary scalar function or operator with the stated arguments and result. No shadowing, competing overloads, parser hooks or concurrent catalog changes.",
  "This certifies parse analysis, column types and collations. Privileges, nullability of runtime values, arithmetic, file and connection access and all other execution effects remain external."]

inductive Ty where
  | string (contents : String)
  | text | texts | bool | int | small | big | bytes | float | single | decimal
  | numeric (precision scale : Nat)
  | ints | floats | vector | dictionary | point | cube | earth | ltree | uuid
  deriving Repr, BEq, DecidableEq

/-- Native pg_type names, including array catalog names. No literal values
are copied into the requirements sent back to the client. -/
def Ty.pg : Ty → Name
  | .string _ => "unknown" | .text => "text" | .texts => "_text" | .bool => "bool"
  | .int => "int4" | .small => "int2" | .big => "int8" | .bytes => "bytea"
  | .float => "float8" | .single => "float4" | .decimal | .numeric .. => "numeric"
  | .ints => "_int4" | .floats => "_float8" | .vector => "int2vector"
  | .dictionary => "regdictionary" | .point => "point"
  | .cube => "cube" | .earth => "earth" | .ltree => "ltree" | .uuid => "uuid"

def Ty.sql : Ty → Name
  | .texts => "text[]" | .int => "int32" | .small => "smallint" | .big => "bigint"
  | .float => "double precision" | .single => "real"
  | .numeric p s => "numeric(" ++ toString p ++ "," ++ toString s ++ ")"
  | .cube => "public.cube" | .earth => "public.earth" | .ltree => "public.ltree"
  | t => t.pg

def Ty.collation : Ty → Option String
  | .text | .texts => some "default"
  | _ => none

structure Signature where
  provider : Name
  name : Name
  arguments : List Ty
  result : Ty
  operator : Bool := false
  deriving Repr, BEq, DecidableEq

private def group (ext : Name) (entries : List (Name × List Ty × Ty)) : List Signature :=
  entries.map fun (n, args, out) => ⟨ext,n,args,out,false⟩

/-- Ordinary, non-variadic scalar entries. Each overload has a separate
identity. A text candidate is preferred for the supported unknown literals. -/
def signatures : List Signature :=
  group "pg_catalog" [
    ("pi",[],.float), ("octet_length",[.bytes],.int), ("abs",[.float],.float)] ++
  group "earthdistance" [
    ("earth",[],.float), ("ll_to_earth",[.float,.float],.earth),
    ("earth_distance",[.earth,.earth],.float), ("earth_box",[.earth,.float],.cube),
    ("latitude",[.earth],.float), ("longitude",[.earth],.float),
    ("gc_to_sec",[.float],.float), ("sec_to_gc",[.float],.float),
    ("geo_distance",[.point,.point],.float)] ++
  group "cube" [
    ("cube",[.float],.cube), ("cube",[.float,.float],.cube),
    ("cube",[.cube,.float],.cube), ("cube",[.cube,.float,.float],.cube),
    ("cube",[.floats],.cube), ("cube",[.floats,.floats],.cube),
    ("cube_ll_coord",[.cube,.int],.float), ("cube_ur_coord",[.cube,.int],.float),
    ("cube_dim",[.cube],.int), ("cube_is_point",[.cube],.bool),
    ("cube_distance",[.cube,.cube],.float), ("cube_subset",[.cube,.ints],.cube)] ++
  group "fuzzystrmatch" [
    ("soundex",[.text],.text), ("daitch_mokotoff",[.text],.texts),
    ("dmetaphone",[.text],.text), ("dmetaphone_alt",[.text],.text),
    ("difference",[.text,.text],.int), ("metaphone",[.text,.int],.text),
    ("levenshtein",[.text,.text],.int), ("levenshtein",[.text,.text,.int,.int,.int],.int),
    ("levenshtein_less_equal",[.text,.text,.int],.int),
    ("levenshtein_less_equal",[.text,.text,.int,.int,.int,.int],.int)] ++
  group "ltree" [
    ("index",[.ltree,.ltree],.int), ("index",[.ltree,.ltree,.int],.int),
    ("subpath",[.ltree,.int],.ltree), ("subpath",[.ltree,.int,.int],.ltree),
    ("lca",[.ltree,.ltree],.ltree), ("lca",[.ltree,.ltree,.ltree],.ltree),
    ("lca",[.ltree,.ltree,.ltree,.ltree],.ltree)] ++
  group "dblink" [
    ("dblink_connect",[.text],.text), ("dblink_connect",[.text,.text],.text),
    ("dblink_connect_u",[.text],.text), ("dblink_connect_u",[.text,.text],.text),
    ("dblink_disconnect",[],.text), ("dblink_disconnect",[.text],.text),
    ("dblink_exec",[.text],.text), ("dblink_exec",[.text,.text],.text),
    ("dblink_exec",[.text,.bool],.text), ("dblink_exec",[.text,.text,.bool],.text),
    ("dblink_open",[.text,.text],.text), ("dblink_open",[.text,.text,.text],.text),
    ("dblink_open",[.text,.text,.bool],.text), ("dblink_open",[.text,.text,.text,.bool],.text),
    ("dblink_close",[.text],.text), ("dblink_close",[.text,.text],.text),
    ("dblink_close",[.text,.bool],.text), ("dblink_close",[.text,.text,.bool],.text),
    ("dblink_error_message",[.text],.text), ("dblink_cancel_query",[.text],.text),
    ("dblink_is_busy",[.text],.int), ("dblink_get_connections",[],.texts),
    ("dblink_build_sql_delete",[.text,.vector,.int,.texts],.text),
    ("dblink_build_sql_update",[.text,.vector,.int,.texts,.texts],.text),
    ("dblink_build_sql_insert",[.text,.vector,.int,.texts,.texts],.text)] ++
  group "adminpack" [
    ("pg_file_rename",[.text,.text],.bool), ("pg_file_rename",[.text,.text,.text],.bool),
    ("pg_file_unlink",[.text],.bool), ("pg_file_write",[.text,.text,.bool],.big)] ++
  group "pageinspect" [
    ("get_raw_page",[.text,.big],.bytes), ("get_raw_page",[.text,.text,.big],.bytes),
    ("page_checksum",[.bytes,.big],.small)] ++
  group "pg_trgm" [("show_trgm",[.text],.texts), ("similarity",[.text,.text],.single)] ++
  group "unaccent" [("unaccent",[.text],.text), ("unaccent",[.dictionary,.text],.text)] ++
  group "pgstattuple" [("pg_relpages",[.text],.big)] ++
  group "uuid-ossp" [
    ("uuid_generate_v1",[],.uuid), ("uuid_generate_v1mc",[],.uuid), ("uuid_generate_v4",[],.uuid),
    ("uuid_ns_dns",[],.uuid), ("uuid_ns_url",[],.uuid), ("uuid_ns_oid",[],.uuid),
    ("uuid_ns_x500",[],.uuid), ("uuid_nil",[],.uuid),
    ("uuid_generate_v3",[.uuid,.text],.uuid), ("uuid_generate_v5",[.uuid,.text],.uuid)] ++
  [⟨"cube","->",[.cube,.int],.float,true⟩, ⟨"cube","~>",[.cube,.int],.float,true⟩,
   ⟨"cube","@>",[.cube,.cube],.bool,true⟩, ⟨"cube","<@",[.cube,.cube],.bool,true⟩]

private def digits (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 12 && s.toList.all Char.isDigit

private def pointLiteral (s : String) : Bool := Id.run do
  unless s.startsWith "(" && s.endsWith ")" do return false
  let [x,y] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  return [x,y].all fun a => digits (if a.startsWith "-" then (a.drop 1).toString else a)

private def labels (s : String) : Bool :=
  s.isEmpty || (s.length ≤ 1024 && (s.splitOn ".").all fun x =>
    !x.isEmpty && x.length ≤ 1000 && x.toList.all (fun c => c.isAlphanum || c == '_'))

/-- A subset of text[] input accepting quoted, unescaped fields.
Unquoted fields or complex escaping require the full array input checker. -/
private def quotedArray (s : String) : Bool := Id.run do
  unless s.startsWith "{" && s.endsWith "}" do return false
  return (((s.drop 1).dropEnd 1).toString.splitOn ",").all fun x =>
    let f := x.trimAscii.toString
    f.length ≥ 2 && f.startsWith "\"" && f.endsWith "\"" &&
      ((f.drop 1).dropEnd 1).toString.toList.all (fun c => c != '"' && c != '\\')

def accepts (arg expected : Ty) : Bool :=
  arg == expected || match arg,expected with
    | .string _,.text => true
    | .string s,.dictionary => s == "unaccent"
    | .string s,.ltree => labels s
    | .string s,.texts => quotedArray s
    | .string s,.vector => s.length ≤ 256 && (s.splitOn " ").all fun n => digits n && n.length ≤ 4
    | .int,.big | .int,.float | .decimal,.float | .ints,.floats | .earth,.cube => true
    | _,_ => false

structure Request where
  name : Name
  operator : Bool
  inputs : List Ty
  deriving Repr, DecidableEq

def Request.candidates (k : Request) : List Signature :=
  signatures.filter fun r => r.name == k.name && r.operator == k.operator &&
    k.inputs.length == r.arguments.length && (k.inputs.zip r.arguments).all (fun (a,b) => accepts a b)

structure Use where
  request : Request
  signature : Signature
  unique : request.candidates = [signature]

/-- Every certified site has a registered signature of the right kind and
arity. In particular no argument can disappear through list truncation. -/
theorem Use.registered (u : Use) :
    u.signature ∈ signatures ∧ u.signature.name = u.request.name ∧
    u.signature.operator = u.request.operator ∧
    u.request.inputs.length = u.signature.arguments.length ∧
    ∀ (i : Nat) a b, u.request.inputs[i]? = some a → u.signature.arguments[i]? = some b →
      accepts a b = true := by
  have member : u.signature ∈ u.request.candidates := by rw [u.unique]; simp
  simp only [Request.candidates,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true] at member
  obtain ⟨reg,⟨⟨name,kind⟩,len⟩,ok⟩ := member
  refine ⟨reg,name,kind,len,?_⟩
  intro i a b src dst
  have paired : (u.request.inputs.zip u.signature.arguments)[i]? = some (a,b) :=
    List.getElem?_zip_eq_some.mpr ⟨src,dst⟩
  exact ok (a,b) (List.mem_of_getElem? paired)

theorem Use.deterministic (u v : Use) (same : u.request = v.request) :
    u.signature = v.signature := by
  have one := u.unique
  rw [same,v.unique] at one
  exact (List.cons.inj one).1.symm

structure Term where
  result : Ty
  uses : List Use

private def application (name : Name) (args : List Term) (op : Bool := false) : Option Term := do
  -- Restrict overloaded stock calls to their exact argument types.
  if name == "abs" then guard (args.map Term.result == [.float])
  let k : Request := ⟨name,op,args.map Term.result⟩
  match h : k.candidates with
  | [row] => return ⟨row.result,args.flatMap Term.uses ++ [⟨k,row,h⟩]⟩
  | _ => none

private def castResult (ty : Ty) : DataType → Option Ty
  | ⟨.text,[]⟩ => if ty matches .string _ then some .text else none
  | ⟨.doublePrecision,[]⟩ => if [.int,.decimal,.float].contains ty then some .float else none
  | ⟨.numeric,[p,s]⟩ => if ty == .float && p > 0 && p ≤ 1000 && s ≤ 1000 then some (.numeric p s) else none
  | ⟨.named ns "point",[]⟩ => do
    let .string raw := ty | none
    guard (ns.all (· == "pg_catalog") && pointLiteral raw)
    return .point
  | _ => none

private def arithmetic (op : BinOp) (a b : Ty) : Option Ty := do
  let numeric := [Ty.int,.decimal,.float]
  guard (numeric.contains a && numeric.contains b)
  match op with
  | .mul | .add | .sub | .div =>
    if a == .float || b == .float then return .float
    if a == .decimal || b == .decimal then return .decimal
    return .int
  | .eq | .ne | .gt | .ge | .lt | .le => return .bool
  | _ => none

/-- Compute child signatures before their parents. A literal that needs a
nontrivial input routine is kept intact until a candidate is selected. -/
def expression : Nat → Advanced.Expr → Option Term
  | 0,_ => none
  | fuel+1, e => do
    match e with
    | .literal (.text s) => return ⟨.string s,[]⟩
    | .literal (.bool _) => return ⟨.bool,[]⟩
    | .literal (.int n) =>
      guard (n ≤ 2147483647)
      return ⟨.int,[]⟩
    | .decimal s =>
      guard (s.length ≤ 64 && decimalLexeme s && !s.toLower.contains 'e')
      return ⟨.decimal,[]⟩
    | .cast arg t =>
      let x ← expression fuel arg
      return ⟨← castResult x.result t,x.uses⟩
    | .array es =>
      guard (!es.isEmpty)
      let xs ← es.mapM (expression fuel)
      if xs.all (fun x => x.result == .int) then return ⟨.ints,xs.flatMap Term.uses⟩
      guard (xs.all (fun x => x.result == .text))
      return ⟨.texts,xs.flatMap Term.uses⟩
    | .unary op arg =>
      let a ← expression fuel arg
      guard (op != .not && [Ty.int,.decimal,.float].contains a.result)
      return a
    | .binary op l r =>
      let a ← expression fuel l
      let b ← expression fuel r
      return ⟨← arithmetic op a.result b.result,a.uses ++ b.uses⟩
    | .isNull arg _ =>
      let a ← expression fuel arg
      return ⟨.bool,a.uses⟩
    | .call [n] args => application n (← args.mapM (expression fuel))
    | .jsonAccess .field arg key => application "->" [← expression fuel arg,← expression fuel key] true
    | .pgScalar (.operatorCall ⟨[],"~>",false⟩ false) args => application "~>" (← args.mapM (expression fuel)) true
    | .containment l r reverse =>
      application (if reverse then "<@" else "@>") [← expression fuel l,← expression fuel r] true
    | _ => none

structure Column where
  name : Name
  type : Ty
  nullable : Bool
  deriving DecidableEq, Repr

private def project : Advanced.SelectItem → Option (Column × List Use)
  | .expression e alias => do
    guard (alias.all TableNamespace.idOK)
    let x ← expression 96 e
    guard (x.uses.any (fun u => u.signature.provider != "pg_catalog"))
    guard (x.result != .ints)
    return (⟨outputName e alias,x.result,!(e matches .isNull ..)⟩,x.uses)
  | _ => none

structure Plan where
  columns : List Column
  uses : List Use

def prepare : Advanced.Query → Option Plan
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    guard (!items.isEmpty && items.length ≤ 1664)
    let projections ← items.mapM project
    return ⟨projections.map Prod.fst,projections.flatMap Prod.snd⟩
  | _ => none

/-- Catalog lookup already accounts for the path, competing overloads and
type identities. None includes ambiguous results. The projected analysis
requires the selected row at every site, including nested calls. -/
abbrev Resolver := Request → Option Signature

def Matches (resolve : Resolver) (p : Plan) : Prop :=
  ∀ u ∈ p.uses, resolve u.request = some u.signature

def Analyzed (resolve : Resolver) (q : Advanced.Query) (columns : List Column) : Prop :=
  ∃ p, prepare q = some p ∧ columns = p.columns ∧ Matches resolve p

def reference (k : Request) : Option Signature :=
  match k.candidates with
  | [row] => some row
  | _ => none

theorem reference_matches (p : Plan) : Matches reference p := by
  intro u _
  simp [reference,u.unique]

theorem analysis_iff (prepared : prepare q = some p) :
    Analyzed resolve q columns ↔ columns = p.columns ∧ Matches resolve p := by
  constructor
  · rintro ⟨other,h,eq,ok⟩
    cases Option.some.inj (h.symm.trans prepared)
    exact ⟨eq,ok⟩
  · exact fun ⟨eq,ok⟩ => ⟨p,prepared,eq,ok⟩

theorem agreement (prepared : prepare q = some p)
    (same : ∀ u ∈ p.uses, a u.request = b u.request) :
    Analyzed a q cols ↔ Analyzed b q cols := by
  rw [analysis_iff prepared,analysis_iff prepared]
  simp only [Matches]
  exact and_congr_right fun _ => forall_congr' fun u => forall_congr' fun mem => by rw [same u mem]

theorem excludes (prepared : prepare q = some p) (used : u ∈ p.uses)
    (wrong : resolve u.request ≠ some u.signature) : ¬ Analyzed resolve q cols := by
  intro ok
  exact wrong (((analysis_iff prepared).mp ok).2 u used)

structure Certificate (schema : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact schema = true
  empty : decodeCatalogJson schema = .ok []
  plan : Plan
  prepared : prepare q = some plan
  checked : Analyzed reference q plan.columns

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  if compact : IndexContract.Lookup.compact schema then
    match empty : decodeCatalogJson schema with
    | .ok [] =>
      match prepared : prepare q with
      | some p => return ⟨compact,empty,p,prepared,p,prepared,rfl,reference_matches p⟩
      | none => none
    | _ => none
  else none

def Certificate.columns (c : Certificate s q) : List Json :=
  c.plan.columns.map fun col => Json.mkObj [("name",toJson col.name),
    ("type",toJson col.type.sql),("nullable",toJson col.nullable)]

def Certificate.collations (c : Certificate s q) : List (Option String) :=
  c.plan.columns.map (fun col => col.type.collation)

private def Use.json (u : Use) : Json :=
  let r := u.signature
  Json.mkObj [("kind",toJson (if r.operator then "operator" else "function")),
    ("provider",toJson r.provider),("name",toJson r.name),("inputs",toJson (u.request.inputs.map Ty.pg)),
    ("arguments",toJson (r.arguments.map Ty.pg)),("result",toJson r.result.pg)]

def Certificate.json (c : Certificate s q) : Json :=
  Json.mkObj [("kind",toJson "select-function-projection"),("status",toJson "valid"),
    ("bindings",toJson (c.plan.uses.map Use.json)),("conditions",toJson conditions)]

end SQLean.SelectContract.FunctionProjection
