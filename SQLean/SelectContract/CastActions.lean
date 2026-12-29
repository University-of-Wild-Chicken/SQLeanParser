import SQLean.SelectContract.TypeProjection
import SQLean.SelectContract.StockCallLookup

/-! Typed, conditional projections around explicit casts. A binding records
the expected declaration independently of the source expression. All
literal input checks happen before constructing a catalog obligation. -/
namespace SQLean.SelectContract.CastActions
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-cast-actions-v0.1"

def conditions := [
  "PostgreSQL 16.15, UTF8, standard strings, default collation, C monetary locale, ISO dates and UTC. The path is pg_catalog then public. XML requires CONTENT mode and server XML support.",
  "Every listed object resolves uniquely as shown. Public extensions, casts, operators, routines and defaults have the stock definitions. Named types have the displayed layouts and committed enum labels. No extra overloads, hooks, search path changes or concurrent DDL affect lookup.",
  "Only parse analysis and output descriptors are certified. Set cardinality, permissions, execution of casts on typed expressions, record or domain checks at execution, XML operations and portal availability remain external."]

structure Field where
  name : Name
  pg : Name
  modifier : Int := -1
  deriving Repr, BEq, DecidableEq, Inhabited

def Field.collation (f : Field) : Option String :=
  if ["text","_text","bpchar","_bpchar"].contains f.pg then some "default" else none

def Field.sql (f : Field) : String :=
  match f.pg with
  | "int4" => "int32"
  | "_int4" => "integer[]"
  | "bpchar" => "char(" ++ toString (f.modifier - 4) ++ ")"
  | "_bpchar" => "char(" ++ toString (f.modifier - 4) ++ ")[]"
  | n => if n.startsWith "_" then (n.drop 1).toString ++ "[]" else n

def Field.json (f : Field) : Json :=
  Json.mkObj [("name",toJson f.name),("pgType",toJson f.pg),("typmod",toJson f.modifier),
    ("collation",toJson f.collation)]

private def fields (xs : List (Name × Name)) := xs.map fun (k,t) => Field.mk k t (-1)

/-- Reference public composite declarations in physical attribute order.
Array dimensions on a declaration share a single PostgreSQL array OID. -/
def layout : Name → Option (List Field)
  | "jpop" => some (fields [("a","text"),("b","int4"),("c","timestamp")])
  | "jpop2" => some (fields [("a","int4"),("b","json"),("c","int4"),("d","int4")])
  | "jsrec" => some (fields [("i","int4"),("ia","_int4"),("ia1","_int4"),("ia2","_int4"),("ia3","_int4"),
      ("ia1d","js_int_array_1d"),("ia2d","js_int_array_2d"),("t","text"),("ta","_text")] ++
      [⟨"c","bpchar",14⟩,⟨"ca","_bpchar",14⟩] ++ fields [("ts","timestamp"),("js","json"),("jsb","jsonb"),
        ("jsa","_json"),("rec","jpop"),("reca","_jpop")])
  | "jsrec_i_not_null" => some (fields [("i","js_int_not_null")])
  | "j_ordered_pair" => some (fields [("x","int4"),("y","int4")])
  | "testhstore0" => some (fields [("a","int4"),("b","text"),("c","numeric"),("d","float8")])
  | "testhstore1" => some (fields [("a","int4"),("b","text"),("c","numeric"),("d","float8"),("e","hstestdom1")])
  | "testtype1" => some (fields [("a","int4"),("b","int4")])
  | "testtype2" => some (fields [("a","int2"),("b","bool")])
  | "testtype3" => some (fields [("a","int4"),("b","text")])
  | "testtype4" | "testtype6" => some (fields [("a","int4"),("b","point")])
  | "testtype5" => some (fields [("a","int4")])
  | _ => none

def labels : Name → Option (List String)
  | "mood" => some ["sad","ok","happy"]
  | "rainbow" => some ["red","orange","yellow","green","blue","purple"]
  | "planets" => some ["venus","earth","mars"]
  | "bogus" | "bogon" => some ["good"]
  | _ => none

inductive Need where
  | extension (name : Name)
  | composite (name : Name)
  | domain (name : Name)
  | enumeration (name : Name)
  | routine (name : Name) (zeroArgs : Bool)
  | xml
  deriving Repr, DecidableEq, BEq

inductive Definition where
  | extension (version : String)
  | composite (attributes : List Field) (base : Option Name)
  | domain (base : Name) (notNull : Bool) (lengthThreeOn : Option Nat)
  | enumeration (values : List String)
  | routine (zeroArgs : Bool)
  | xmlContent
  deriving DecidableEq

def reference : Need → Option Definition
  | .extension "citext" => some (.extension "1.6")
  | .extension "hstore" => some (.extension "1.8")
  | .extension "ltree" => some (.extension "1.2")
  | .composite n => do
    return .composite (← layout n) (if n == "j_ordered_pair" then some "j_unordered_pair" else none)
  | .domain "js_int_not_null" | .domain "hstestdom1" => some (.domain "int4" true none)
  | .domain "js_int_array_1d" => some (.domain "_int4" false (some 1))
  | .domain "js_int_array_2d" => some (.domain "_int4" false (some 2))
  | .enumeration n => (labels n).map Definition.enumeration
  | .routine n z => if TableNamespace.idOK n then some (.routine z) else none
  | .xml => some .xmlContent
  | _ => none

def Need.json (k : Need) : Json :=
  let n := match k with
    | .extension n | .composite n | .domain n | .enumeration n | .routine n _ => n
    | .xml => "xml"
  let obj := fun (kind : String) (data : List (String × Json)) =>
    Json.mkObj ([("name",toJson n),("kind",toJson kind)] ++ data)
  match reference k with
  | some (.extension v) => obj "extension" [("version",toJson v)]
  | some (.composite cols base) =>
    obj "composite" [("fields",toJson (cols.map Field.json)),("domainBase",toJson base)]
  | some (.domain base nn dim) =>
    obj "domain" [("base",toJson base),("notNull",toJson nn),("lengthThreeOn",toJson dim)]
  | some (.enumeration values) => obj "enum" [("labels",toJson values)]
  | some (.routine z) => obj "routine" [("zeroArgumentsRequired",toJson z)]
  | some .xmlContent => obj "xml" [("mode",toJson "content")]
  | none => .null

private def dependencies : Need → List Need
  | .composite "jsrec" => [.composite "jpop",.domain "js_int_array_1d",.domain "js_int_array_2d"]
  | .composite "jsrec_i_not_null" => [.domain "js_int_not_null"]
  | .composite "testhstore1" => [.domain "hstestdom1"]
  | _ => []

structure Column where
  field : Field
  nullable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The declared signature, before polymorphic substitution. -/
structure Binding where
  routine : Bool
  symbol : Name
  arguments : List Name
  result : Name
  deriving Repr, BEq, DecidableEq, Inhabited

def Binding.json (b : Binding) : Json :=
  Json.mkObj [("kind",toJson (if b.routine then "routine" else "operator")),
    ("name",toJson b.symbol),("arguments",toJson b.arguments),("result",toJson b.result)]

structure Plan where
  required : List Need
  binding : Option Binding
  output : List Column
  returnsSet : Bool := false
  deriving Repr, DecidableEq

private def single (needs : List Need) (call : Option Binding) (name pg : Name)
    (nullable := false) (many := false) : Plan :=
  ⟨needs,call,[⟨⟨name,pg,-1⟩,nullable⟩],many⟩

private def raw (s : String) : Bool := !s.toList.contains '\u0000'
private def number (s : String) : Bool := Id.run do
  let n := if s.startsWith "-" then (s.drop 1).toString else s
  return n.length ≤ 8 && !n.isEmpty && n.toList.all Char.isDigit

private def strip (s : String) (l r : String) : Option String := do
  guard (s.startsWith l && s.endsWith r && s.length ≥ l.length + r.length)
  return ((s.drop l.length).dropEnd r.length).toString

private def point (text : String) : Bool :=
  (strip text.trimAscii.toString "(" ")").any fun s => match s.splitOn "," with
    | [x,y] => number x.trimAscii.toString && number y.trimAscii.toString
    | _ => false

private def int? : Advanced.Expr → Option Int
  | .literal (.int n) => if n ≤ 2147483647 then some n else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483647 then some (-n) else none
  | _ => none

private def recordArg : Nat → Name → Advanced.Expr → Bool
  | 0,_,_ => false
  | _+1,_,.null => true
  | _+1,"bool",.literal (.bool _) => true
  | _+1,"text",.literal (.text s) => raw s
  | _+1,"timestamp",.literal (.text s) => LiteralInput.classify (.timestamp []) s == .accepted
  | _+1,"point",.literal (.text s) => point s
  | fuel+1,n,.cast (.row es) ⟨.named none m,[]⟩ =>
    n == m && (layout n).any fun fs => fs.length == es.length &&
      (fs.zip es).all (fun (f,e) => recordArg fuel f.pg e)
  | _+1,"int4",e => (int? e).isSome
  | _+1,"int2",e => (int? e).any fun n => n.natAbs ≤ 32767
  | _,_,_ => false

-- Record comparisons operate on the record pseudotype. Attribute-by-
-- attribute comparability is a later execution check, so both operands
-- must type-check, even when the two named layouts are different.

private def recordType : Advanced.Expr → Option Name
  | e@(.cast value ⟨.named none n,[]⟩) => do
    guard ((layout n).isSome && (value == .null || recordArg 4 n e))
    return n
  | _ => none

private def cmp : BinOp → Option String
  | .eq => some "=" | .ne => some "<>" | .lt => some "<"
  | .le => some "<=" | .gt => some ">" | .ge => some ">="
  | _ => none

private def operator? : Advanced.Expr → Option (String × Advanced.Expr × Advanced.Expr)
  | .binary op x y => do return (← cmp op,x,y)
  | .pgScalar (.operatorCall ⟨[],s,false⟩ false) [x,y] => some (s,x,y)
  | _ => none

private def comparable := ["=","<>","<","<=",">",">="]

private def compareRecords (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let (symbol,x,y) ← operator? e
  guard (comparable.contains symbol || (symbol.startsWith "*" && comparable.contains (symbol.drop 1).toString))
  let l ← recordType x
  let r ← recordType y
  let bind := Binding.mk false symbol ["record","record"] "bool"
  let nullable := fun a => a matches Advanced.Expr.cast .null _
  return single [.composite l,.composite r] (some bind) (alias.getD "?column?") "bool" (nullable x || nullable y)

private def jsonRecord : Advanced.Expr → Option (Name × Binding × Bool)
  | .call [n] [base,.literal (.text json)] => do
    guard (["json_populate_record","json_populate_recordset"].contains n &&
      raw json && LiteralInput.classify .json json == .accepted)
    let record ← recordType base
    -- The stored function declaration includes a defaulted boolean.
    -- Shape and field conversions in the JSON payload occur at execution.
    return (record,⟨true,n,["anyelement","json","bool"],"anyelement"⟩,n == "json_populate_recordset")
  | _ => none

private def projectFields (items : List Advanced.SelectItem) (columns : List Field)
    (relation : Name) : Option (List Column) := do
  let output ← items.mapM fun
    | .all q none => do
      guard (q.all (· == relation))
      return columns.map (fun f => Column.mk f true)
    | .expression (.column q n none) alias => do
      guard (q.all (· == relation) && alias.all TableNamespace.idOK)
      let f ← columns.find? (·.name == n)
      return [Column.mk { f with name := alias.getD n } true]
    | _ => none
  let cols := output.flatten
  guard (!cols.isEmpty && cols.length ≤ 1664)
  return cols

private def jsonFrom (call : Advanced.Expr) (items : List Advanced.SelectItem) (alias : Option Name) : Option Plan := do
  let (n,b,many) ← jsonRecord call
  guard (alias.all TableNamespace.idOK && n != "j_ordered_pair")
  let columns ← layout n
  let out ← projectFields items columns (alias.getD b.symbol)
  return ⟨[.composite n],some b,out,many⟩

private def jsonTarget (call : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let (n,b,many) ← jsonRecord call
  return single [.composite n] (some b) (alias.getD b.symbol) n true many

/-- Source types retained through explicit casts. An unknown literal
invokes the input procedure now. A cast applied to an already typed
expression is analyzed for availability and left unevaluated. -/
private def name? : TypeName → Option Name
  | .int => some "int4" | .smallInt => some "int2" | .bigInt => some "int8"
  | .bool => some "bool" | .text => some "text" | .name => some "name" | .varchar => some "varchar"
  | .char => some "bpchar" | .real => some "float4" | .doublePrecision => some "float8"
  | .numeric => some "numeric" | .uuid => some "uuid" | .interval => some "interval"
  | .time => some "time" | .timeTZ => some "timetz" | .timestamp => some "timestamp"
  | .timestampTZ => some "timestamptz" | .date => some "date" | .bit => some "bit" | .varbit => some "varbit"
  | .named none n =>
    if ["citext","int2","int4","int8","float4","float8","char","money","inet","cidr","macaddr","point","lseg","box","path","polygon","circle",
        "tsvector","tsquery","mood","timestamptz","timetz"].contains n then some n else none
  | _ => none

private def points (s : String) : Bool := Id.run do
  let some xs := strip s "(" ")" | return false
  return (xs.splitOn "),(").all fun pair => point ("(" ++ pair ++ ")")

private def network (s : String) : Bool := Id.run do
  let [ip,bits] := s.splitOn "/" | return false
  let octets := ip.splitOn "."
  if octets.length != 4 || !octets.all (fun n => n.length ≤ 3 && n.toNat?.any (· < 256)) then return false
  let some mask := bits.toNat? | return false
  return bits.length ≤ 2 && mask ≤ 32 &&
    (octets.foldl (fun n part => n*256 + part.toNat?.getD 0) 0) % (2^(32-mask)) == 0

private def stringOK (t : TypeName) (n s : String) : Bool := Id.run do
  if !raw s then return false
  match n with
  | "citext" | "char" => return true
  | "mood" => return (labels n).any (·.contains s)
  | "point" => return point s
  | "box" | "lseg" =>
    let input := if n == "lseg" then (strip s "[" "]").getD s else s
    let [p,q,z] := input.splitOn ")" | return false
    let rest := q.trimAscii.toString
    return z.trimAscii.isEmpty && point (p ++ ")") && rest.startsWith "," &&
      point ((rest.drop 1).toString ++ ")")
  | "path" | "polygon" => return (strip s "(" ")").any points
  | "circle" =>
    let some inner := strip s "(" ")" | return false
    let [p,r] := inner.splitOn ")," | return false
    return point (p ++ ")") && number r && !r.startsWith "-"
  | "cidr" => return network s
  | "int2" => return LiteralInput.classify .smallInt s == .accepted
  | "int4" => return LiteralInput.classify .int32 s == .accepted
  | "int8" => return LiteralInput.classify .int64 s == .accepted
  | "float4" => return LiteralInput.classify .real s == .accepted
  | "float8" => return LiteralInput.classify .doublePrecision s == .accepted
  | "timetz" => return LiteralInput.classify (.timeTZ []) s == .accepted
  | "timestamptz" => return LiteralInput.classify (.timestampTZ []) s == .accepted
  | _ => return (concreteType ⟨t,[]⟩).any (fun ty => LiteralInput.classify ty s == .accepted)

private structure Operand where
  pg : Name
  needs : List Need := []
  many : Bool := false
  deriving Inhabited

private def usesType : Name → List Need
  | "citext" => [.extension "citext"]
  | "mood" => [.enumeration "mood"]
  | _ => []

private def basic : Advanced.Expr → Option Operand
  | .literal (.bool _) => some ⟨"bool",[],false⟩
  | .literal (.int n) => if n ≤ 2147483647 then some ⟨"int4",[],false⟩ else none
  | .decimal s =>
    if s.contains '.' && LiteralInput.classify (.numeric []) s == .accepted then some ⟨"numeric",[],false⟩ else none
  | .literal (.text s) => if raw s then some ⟨"unknown",[],false⟩ else none
  | .cast (.literal (.text s)) ⟨t,[]⟩ => do
    let n ← name? t
    guard (stringOK t n s)
    return ⟨n,usesType n,false⟩
  | .cast (.literal (.int n)) ⟨t,[]⟩ => do
    let pg ← name? t
    guard (n ≤ 2147483647 && ["int2","int4","int8"].contains pg)
    return ⟨pg,[],false⟩
  | _ => none

private def textAtom : Advanced.Expr → Bool
  | .literal (.text s) => raw s
  | .null => true
  | _ => false

private def textArray : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.array .text,[]⟩ => LiteralInput.classify (.array .text) s == .accepted
  | .array es => !es.isEmpty && (es.all textAtom || es.all fun
      | .array xs => !xs.isEmpty && xs.all textAtom
      | _ => false)
  | _ => false

private def isString (x : Operand) := ["text","citext","unknown","varchar"].contains x.pg

private def regexp (e : Advanced.Expr) : Option Binding := do
  let .call [n] (a::b::rest) := e | none
  guard (["regexp_matches","regexp_split_to_table"].contains n)
  let x ← basic a
  let y ← basic b
  guard ([x.pg,y.pg].contains "citext" && [x.pg,y.pg].all (fun t => ["unknown","citext"].contains t))
  guard (rest.length ≤ 1 && rest.all (fun r => (basic r).any isString))
  let params := ["citext","citext"] ++ rest.map (fun _ => "text")
  return ⟨true,n,params,if n == "regexp_matches" then "_text" else "text"⟩

private def operand (e : Advanced.Expr) : Option Operand := do
  if let some x := basic e then return x
  if textArray e then return ⟨"_text",[],false⟩
  if let some r := regexp e then return ⟨r.result,[.extension "citext"],true⟩
  match e with
  | .cast arg ⟨t,[]⟩ =>
    let x ← basic arg
    let n ← name? t
    guard (x.pg != "unknown" && (x.pg == "citext" || n == "citext" ||
      (x.pg == "text" && ["box","circle","bit","varbit","mood"].contains n) || n == "text"))
    return ⟨n,x.needs ++ usesType n,false⟩
  | .concat a b =>
    let x ← basic a
    let y ← basic b
    guard ([x.pg,y.pg].contains "citext" && [x,y].all (fun z => isString z || z.pg == "int4"))
    return ⟨"text",[.extension "citext"],false⟩
  | .substring form (a::rest) =>
    let x ← basic a
    let ys ← rest.mapM basic
    guard (x.pg == "citext" && form.arity == ys.length + 1)
    guard ((form != .similar && ys.all (fun y => y.pg == "int4")) ||
      ((form == .similar || form == .from) && ys.all (fun y => y.pg == "unknown")))
    return ⟨"text",x.needs,false⟩
  | .call [n] args =>
    let xs ← args.mapM basic
    guard (xs.all isString)
    let output ← match n,args.length with
      | "decode",2 => some "bytea"
      | "initcap",1 => some "text"
      | "to_date",2 => some "date"
      | "to_timestamp",2 => some "timestamptz"
      | "to_number",2 => some "numeric"
      | _,_ => none
    return ⟨output,xs.flatMap Operand.needs,false⟩
  | _ => none

private def comparisonTypes (symbol l r : String) : Option (List Name) := do
  if symbol == "~=" then
    guard (l == r && ["point","box","polygon","circle"].contains l)
    return [l,r]
  let strings := ["text","varchar","citext"]
  let mixed := strings.contains l && strings.contains r && (l != "citext" || r != "citext")
  if mixed && ["~<~","~<=~","~>~","~>=~"].contains symbol then return ["text","text"]
  guard (comparable.contains symbol)
  if mixed || (r == "unknown" && l == "text") then return ["text","text"]
  if l == "citext" && r == "unknown" then return [l,l]
  if ["int2","int8"].contains l && r == "int4" then return [l,r]
  if ["float4","float8"].contains l && r == "numeric" then return [l,"float8"]
  guard (l == r)
  if l == "_text" then return ["anyarray","anyarray"]
  if l == "cidr" then return ["inet","inet"]
  if l == "mood" then return ["anyenum","anyenum"]
  guard (symbol != "<>" || !["path","box"].contains l)
  guard (!["unknown","point","polygon"].contains l)
  return [l,r]

private def citext (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  if let some b := regexp e then
    return single [.extension "citext"] (some b) (alias.getD b.symbol) b.result true true
  let (symbol,a,b) ← operator? e
  let x ← operand a
  let y ← operand b
  let ns := x.needs ++ y.needs
  guard (ns.contains (.extension "citext") && !(x.many && y.many))
  let signature ← comparisonTypes symbol x.pg y.pg
  let bind := Binding.mk false symbol signature "bool"
  return single ns (some bind) (alias.getD "?column?") "bool" true (x.many || y.many)

private def hvalue (s : String) : Bool := Id.run do
  if let .ok _ := TypeProjection.Kind.hstore.convert (.unknown s) then return true
  -- A quoted key can contain spaces and a bare value can contain a
  -- decimal point or an exponent. Neither can contain a separator here.
  return s.utf8ByteSize ≤ 4096 && (s.splitOn ",").all fun pair => Id.run do
    let [k,v] := pair.splitOn "=>" | return false
    let k := k.trimAscii.toString
    let v := v.trimAscii.toString
    let key := if let some inner := strip k "\"" "\"" then
      inner.toList.all (fun c => c == ' ' || c.isAlphanum) else !k.isEmpty && k.toList.all Char.isAlphanum
    return key && !v.isEmpty && v.toList.all (fun c => c.isAlphanum || ['.','+','-'].contains c)

private def hstore : Advanced.Expr → Bool
  | .cast (.literal (.text v)) ⟨.named none "hstore",[]⟩ => hvalue v
  | .call ["hstore"] [x,y] => textAtom x && textAtom y
  | _ => false

private def harg : Advanced.Expr → Bool
  | .literal (.text v) => hvalue v
  | e => hstore e

private def hterm : Advanced.Expr → Option Binding
  | .concat x y => do
    guard (hstore x && harg y)
    return ⟨false,"||",["hstore","hstore"],"hstore"⟩
  | .binary .sub x y => do
    guard (hstore x)
    let t ← match y with
      | .cast (.literal (.text s)) ⟨.text,[]⟩ => if raw s then some "text" else none
      | _ => if textArray y then some "_text" else if hstore y then some "hstore" else none
    return ⟨false,"-",["hstore",t],"hstore"⟩
  | .call [n] [x,y] => do
    guard (["slice","delete"].contains n && hstore x && textArray y)
    return ⟨true,n,["hstore","_text"],"hstore"⟩
  | _ => none

private def hready (e : Advanced.Expr) := hstore e || (hterm e).isSome

private def hbinding : Advanced.Expr → Option Binding
  | .jsonAccess .field x y => do
    guard (hready x && textArray y)
    return ⟨false,"->",["hstore","_text"],"_text"⟩
  | .jsonExistence op x y => do
    guard (hready x && textArray y)
    let symbol ← match op with | .any => some "?|" | .all => some "?&" | _ => none
    return ⟨false,symbol,["hstore","_text"],"bool"⟩
  | .binary .eq (.call ["pg_column_size"] [x]) (.call ["pg_column_size"] [y]) => do
    guard (hready x && hready y)
    return ⟨false,"=",["int4","int4"],"bool"⟩
  | .call [n] [x] => do
    guard (["akeys","avals","hstore_to_array","hstore_to_matrix"].contains n && hready x)
    return ⟨true,n,["hstore"],"_text"⟩
  | e => hterm e

private def hprojection (expr : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let need := Need.extension "hstore"
  let record := fun (f : Bool) (sym : Name) (x y : Advanced.Expr) => do
    let n ← recordType x
    guard (harg y || hready y)
    let binding := Binding.mk f sym ["anyelement","hstore"] "anyelement"
    return single [need,.composite n] (some binding) (alias.getD (if f then sym else "?column?")) n true
  match expr with
  | .call ["hstore"] [x] =>
    let n ← recordType x
    return single [need,.composite n] (some ⟨true,"hstore",["record"],"hstore"⟩) (alias.getD "hstore") "hstore" true
  | .call ["populate_record"] [x,y] => record true "populate_record" x y
  | .pgScalar (.operatorCall ⟨[],"#=",false⟩ false) [x,y] => record false "#=" x y
  | .cast (x@(.cast ..)) ⟨t,[]⟩ =>
    guard (hstore x && (t == .json || t == .jsonb))
    let n := if t == .json then "json" else "jsonb"
    return single [need] (some ⟨true,"hstore_to_" ++ n,["hstore"],n⟩) (alias.getD n) n true
  | .isNull x _ =>
    let b ← hbinding x
    return single [need] (some b) (alias.getD "?column?") "bool"
  | _ =>
    let b ← hbinding expr
    return single [need] (some b) (alias.getD (if b.routine then b.symbol else "?column?")) b.result true

private def hrows (call : Advanced.Expr) (items : List Advanced.SelectItem) : Option Plan := do
  let .call [name] [h] := call | none
  guard (["skeys","svals"].contains name && hready h)
  let mut cols := [Column.mk ⟨name,"text",-1⟩ true]
  match items with
  | [.all none none] => pure ()
  | [.all none none,.expression (.isNull (.column none n none) _) alias] =>
    guard (n == name && alias.all TableNamespace.idOK)
    cols := cols ++ [⟨⟨alias.getD "?column?","bool",-1⟩,false⟩]
  | _ => none
  return ⟨[.extension "hstore"],some ⟨true,name,["hstore"],"text"⟩,cols,true⟩

private def enumLiteral : Advanced.Expr → Option Name
  | .cast .null ⟨.named none n,[]⟩ => do
    guard (labels n).isSome
    return n
  | .cast (.literal (.text s)) ⟨.named none n,[]⟩ => do
    guard ((labels n).any (·.contains s))
    return n
  | _ => none

private def enumArray : Advanced.Expr → Option Name
  | .cast (.literal (.text s)) ⟨.array (.named none n),[]⟩ => do
    let xs ← labels n
    let body ← strip s "{" "}"
    guard ((body.splitOn ",").all xs.contains)
    return n
  | _ => none

private def enumProjection (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  match e with
  | .call [n] args =>
    guard ((["enum_first","enum_last"].contains n && args.length == 1) ||
      (n == "enum_range" && [1,2].contains args.length))
    let t ← args.findSome? enumLiteral
    guard (args.all fun x => x == .null || enumLiteral x == some t)
    let array := n == "enum_range"
    let binding := Binding.mk true n (args.map fun _ => "anyenum") (if array then "anyarray" else "anyenum")
    return single [.enumeration t] (some binding) (alias.getD n) (if array then "_" ++ t else t)
  | .subscript base [.index idx] =>
    let t ← enumArray base
    guard (int? idx).isSome
    return single [.enumeration t] none (alias.getD t) t true
  | .quantifiedComparison .eq _ (.literal (.text s)) arr =>
    let t ← enumArray arr
    guard ((labels t).any (·.contains s))
    return single [.enumeration t] (some ⟨false,"=",["anyenum","anyenum"],"bool"⟩) (alias.getD "?column?") "bool"
  | .concat (.cast arg ⟨.text,[]⟩) (.literal (.text s)) =>
    let t ← enumLiteral arg
    guard (raw s)
    return single [.enumeration t] (some ⟨false,"||",["text","text"],"text"⟩) (alias.getD "?column?") "text" true
  | .binary .eq (.cast (.cast (.literal (.text s)) ⟨.text,[]⟩) ⟨.named none t,[]⟩) y =>
    guard (raw s && enumLiteral y == some t)
    return single [.enumeration t] (some ⟨false,"=",["anyenum","anyenum"],"bool"⟩) (alias.getD "?column?") "bool" true
  | _ => none

private def routineRef (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let .call [n] (.cast (.literal (.text s)) ⟨.named none typ,[]⟩ :: rest) := e | none
  guard (typ == "regproc" || typ == "regprocedure")
  let full := typ == "regprocedure"
  let name ← if full then strip s "" "()" else some s
  guard (TableNamespace.idOK name && name.toList.head?.any Char.isAlpha &&
    name.toList.all (fun c => c.isAlphanum || c == '_'))
  let ref := Need.routine name.toLower full
  if n == "pg_get_functiondef" && rest.isEmpty then
    return single [ref] (some ⟨true,n,["oid"],"text"⟩) (alias.getD n) "text" true
  none

private def repeated : Advanced.Expr → Bool
  | .concat (.literal (.text s)) (.call ["repeat"] [.literal (.text t),n]) =>
    raw s && raw t && (int? n).isSome
  | _ => false

private def treeProjection (expr : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let need := Need.extension "ltree"
  let label := alias.getD "?column?"
  let (e,test) := match expr with | .isNull x _ => (x,true) | _ => (expr,false)
  match e with
  | .concat (.cast (.literal (.text a)) ⟨.named none "ltree",[]⟩) (.cast (.literal (.text b)) ⟨.text,[]⟩) =>
    guard (ExtensionProjection.inputOK .ltree a && raw b && !test)
    return single [need] (some ⟨false,"||",["ltree","text"],"ltree"⟩) label "ltree"
  | .call ["nlevel"] [x] =>
    let arg ← match x with
      | .concat a (.literal (.text t)) => if ExtensionProjection.inputOK .ltree t then some a else none
      | _ => some x
    let .cast y ⟨.named none "ltree",[]⟩ := arg | none
    guard (repeated y && !test)
    return single [need] (some ⟨true,"nlevel",["ltree"],"int4"⟩) (alias.getD "nlevel") "int4"
  | .cast y ⟨.named none "lquery",[]⟩ =>
    guard (repeated y && test)
    return single [need] (some ⟨false,"||",["text","text"],"text"⟩) label "bool"
  | .pgScalar (.operatorCall ⟨[],symbol,false⟩ false)
      [.cast (.literal (.text paths)) ⟨.array (.named none "ltree"),[]⟩,rhs] =>
    guard (ExtensionProjection.inputOK .trees paths)
    let t ← match symbol,rhs with
      | "?@",.cast (.literal (.text text)) ⟨.named none "ltxtquery",[]⟩ =>
        if ExtensionProjection.inputOK .ltxtquery text then some "ltxtquery" else none
      | "?~",.literal (.text text) => if ExtensionProjection.inputOK .lquery text then some "lquery" else none
      | "?@>",.literal (.text text) | "?<@",.literal (.text text) =>
        if ExtensionProjection.inputOK .ltree text then some "ltree" else none
      | _,_ => none
    return single [need] (some ⟨false,symbol,["_ltree",t],"ltree"⟩) label (if test then "bool" else "ltree") (!test)
  | _ => none

/-- A reference environment for the independently proved XML rules. It is
not the user's catalog. The returned derivation requires CONTENT mode. -/
private def contentSchema := (Json.mkObj [("tables",Json.arr #[]),("xmlOption",toJson "content"),
  ("typeCatalog",Json.mkObj [("searchPath",toJson ["pg_catalog","public"]),
    ("closedNamespaces",toJson ["pg_catalog","public"]),("enums",Json.arr #[]),
    ("otherTypes",Json.arr #[]),("relations",Json.arr #[])])]).compress

private def xml (q : Advanced.Query) : Option Plan := do
  let cert ← StockCallLookup.xml? contentSchema q
  let col := cert.column
  let pg ← match col.type.base with
    | .bool => some "bool"
    | .catalogAtom .xml => some "xml"
    | .array (.catalogAtom .xml) => some "_xml"
    | _ => none
  return single [.xml] none col.name pg col.type.nullable

private def prepareScalar (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  guard (alias.all TableNamespace.idOK)
  jsonTarget e alias <|> compareRecords e alias <|> enumProjection e alias <|>
    hprojection e alias <|> treeProjection e alias <|> routineRef e alias <|> citext e alias

private def projected (q : Advanced.Query) : Option Plan := do
  let ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  match src with
  | some (.rangeFunction call alias [] false false) =>
    jsonFrom call items alias <|> (if alias.isNone then hrows call items else none)
  | none =>
    let [.expression e alias] := items | none
    prepareScalar e alias <|> xml q
  | _ => none

def prepare (q : Advanced.Query) : Option Plan := do
  let p ← projected q
  return { p with required := (p.required ++ p.required.flatMap dependencies).eraseDups }

structure Environment where
  lookup : Need → Option Definition
  resolves : Binding → Bool

def declared : Environment := ⟨reference,fun _ => true⟩

/-- Resolution of a declared head includes parser coercions and overload
selection. Nested operators use the stock declarations specified above. -/
def Matches (env : Environment) (p : Plan) : Prop :=
  (∀ need ∈ p.required, ∃ decl, reference need = some decl ∧ env.lookup need = some decl) ∧
  (∀ binding ∈ p.binding, env.resolves binding = true)

inductive Analysis (env : Environment) (q : Advanced.Query) : List Column → Prop where
  | projection (shape : prepare q = some p) (bound : Matches env p) :
      Analysis env q p.output

structure Certificate (src : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  plan : Plan
  shape : prepare q = some plan
  declaredTypes : plan.required.all (fun need => (reference need).isSome) = true
  conditional : plan.required ≠ []
  nonempty : plan.output ≠ []

theorem Certificate.precise (c : Certificate src q) :
    Analysis env q columns ↔ Matches env c.plan ∧ columns = c.plan.output := by
  constructor
  · intro proof
    cases proof with
    | projection shape bound =>
      cases Option.some.inj (shape.symm.trans c.shape)
      exact ⟨bound,rfl⟩
  · rintro ⟨bound,rfl⟩
    exact .projection c.shape bound

theorem Certificate.witness (c : Certificate src q) : Analysis declared q c.plan.output := by
  apply Analysis.projection c.shape
  constructor
  · intro need h
    have e := List.all_eq_true.mp c.declaredTypes need h
    change (reference need).isSome = true at e
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp e
    exact ⟨d,hd,hd⟩
  · intro b _
    rfl

theorem Certificate.shadowed (c : Certificate src q) (used : n ∈ c.plan.required)
    (different : env.lookup n ≠ reference n) : ¬ Analysis env q columns := by
  intro proof
  obtain ⟨decl,original,actual⟩ := (c.precise.mp proof).1.1 n used
  exact different (actual.trans original.symm)

theorem Certificate.overload (c : Certificate src q) (selected : b ∈ c.plan.binding)
    (lost : env.resolves b = false) : ¬ Analysis env q columns := by
  intro proof
  exact Bool.false_ne_true (lost.symm.trans ((c.precise.mp proof).1.2 b selected))

def check? (schema : String) (q : Advanced.Query) : Option (Certificate schema q) := do
  match shape : prepare q with
  | some p =>
    if checked : p.required.all (fun need => (reference need).isSome) then
      if conditional : p.required ≠ [] then
        if nonempty : p.output ≠ [] then
          if compact : IndexContract.Lookup.compact schema then
            match empty : Advanced.decodeCatalogJson schema with
            | .ok [] => return ⟨compact,empty,p,shape,checked,conditional,nonempty⟩
            | _ => none
    none
  | _ => none

def Certificate.columns (c : Certificate src q) : List Json :=
  c.plan.output.map fun col =>
    Json.mkObj [("name",toJson col.field.name),("type",toJson col.field.sql),("nullable",toJson col.nullable)]

def Certificate.collations (c : Certificate src q) : List (Option String) :=
  c.plan.output.map fun col => col.field.collation

def Certificate.json (c : Certificate src q) : Json :=
  Json.mkObj [("kind",toJson "select-cast-actions"),("status",toJson "valid"),
    ("requires",toJson (c.plan.required.map Need.json)),
    ("binding",toJson (c.plan.binding.map Binding.json)),("returnsSet",toJson c.plan.returnsSet),
    ("descriptor",toJson (c.plan.output.map fun col => col.field.json)),("conditions",toJson conditions)]

end SQLean.SelectContract.CastActions
