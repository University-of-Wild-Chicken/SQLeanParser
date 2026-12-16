import SQLean.PostgresGrammar.Generated.Symbols
import SQLean.InitialCatalog.Query
import SQLean.SelectContract.Spec
import Lean.Data.Json

/-! PostgreSQL 16.15 input judgments for closed casts in a CTAS target list.
A known type OID is insufficient. Each item also needs an input or coercion
rule. A domain's declared identity survives in the SQL descriptor even though
RowDescription reports its base OID and base typmod. -/
namespace SQLean.InitialCatalog.DescribedLiterals
open Advanced SelectContract

structure Attribute where
  label : Name
  typeSchema : Name
  typeName : Name
  typeOid : Nat
  baseOid : Nat
  baseModifier : Int
  typeCollation : Option Name
  formatType : String
  deriving Lean.ToJson

private def digits (s : String) (maxLength : Nat) : Bool :=
  !s.isEmpty && s.length ≤ maxLength && s.toList.all Char.isDigit

private def unsigned (s : String) (maxValue : Nat) : Option Nat := do
  guard (digits s 20 && (s.length == 1 || !s.startsWith "0"))
  let n ← s.toNat?
  guard (n ≤ maxValue)
  return n

/-- A fixed-point subset makes point equality exact enough for line_in's
coincidence check. Distinct coordinates differ by at least 0.0001. -/
private def coordinate (s : String) : Option Int := do
  let s := s.trimAscii.toString
  let neg := s.startsWith "-"
  let body := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let (a,b) ← match body.splitOn "." with
    | [whole] => some (whole,"0")
    | [whole,frac] => some (whole,frac)
    | _ => none
  guard (digits a 6 && digits b 4)
  let n := (← a.toNat?) * 10000 + (← b.toNat?) * 10^(4-b.length)
  return if neg then -Int.ofNat n else Int.ofNat n

private def stripPair (s left right : String) : Option String := do
  guard (s.length ≥ 2 && s.startsWith left && s.endsWith right)
  return ((s.drop 1).dropEnd 1).toString

private def point (s : String) : Option (Int × Int) := do
  let [a,b] := (← stripPair s.trimAscii.toString "(" ")").splitOn "," | none
  return (← coordinate a,← coordinate b)

private def points (s : String) : Option (List (Int × Int)) := do
  let parts := s.splitOn "),("
  guard (parts.length ≤ 256)
  parts.zipIdx.mapM fun (part,i) => do
    let left := if i == 0 then "" else "("
    let right := if i+1 == parts.length then "" else ")"
    point (left ++ part ++ right)

private def geometry (kind : CatalogAtom) (raw : String) : Bool := Id.run do
  let s := raw.trimAscii.toString
  match kind with
  | .point => return (point s).isSome
  | .line =>
    let some [a,b] := points s | return false
    return a != b
  | .circle =>
    let [x,y,r] := s.splitOn "," | return false
    return (coordinate x).isSome && (coordinate y).isSome && (coordinate r).any (· ≥ 0)
  | .lseg | .box | .path | .polygon =>
    let xs := stripPair s "(" ")" <|>
      (if kind == .path || kind == .lseg then stripPair s "[" "]" else none)
    let some ps := xs.bind points | return false
    return match kind with
      | .path => !ps.isEmpty
      | .polygon => ps.length ≥ 3
      | _ => ps.length == 2
  | _ => return false

private def cidr (s : String) : Bool := Id.run do
  let [addr,mask] := s.splitOn "/" | return false
  let some bits := unsigned mask 32 | return false
  let some octets := (addr.splitOn ".").mapM (unsigned · 255) | return false
  let value := octets.foldl (fun n k => n * 256 + k) 0
  return octets.length == 4 && value % 2^(32-bits) == 0

/-- Snapshot members must be ordered and in [xmin,xmax). Restrict the
numeric fragment to positive decimal transaction IDs shared by both
snapshot types. -/
private def snapshot (s : String) : Bool := Id.run do
  let [xmin,xmax,xip] := s.splitOn ":" | return false
  let xid := (unsigned · 9223372036854775807)
  let some lo := xid xmin | return false
  let some hi := xid xmax | return false
  unless 0 < lo && lo ≤ hi do return false
  if xip.isEmpty then return true
  let ids := xip.splitOn ","
  if ids.length > 1024 then return false
  let mut previous := lo - 1
  for token in ids do
    let some x := xid token | return false
    unless previous < x && x < hi do return false
    previous := x
  return true

private def fixed (s : String) (k : Nat) : Option Nat := do
  guard (s.length == k && digits s k)
  s.toNat?

/-- Convert valid, non-BC ISO endpoints to civil seconds. Dates and
timestamps have different endpoint grammars. Leap years use the
proleptic Gregorian calendar. -/
private def civilSeconds (dateOnly : Bool) (raw : String) : Option Nat := do
  let (day,time) ← match raw.trimAscii.toString.splitOn " " with
    | [d] => do guard dateOnly; pure (d,"00:00:00")
    | [d,t] => do guard (!dateOnly); pure (d,t)
    | _ => none
  let [year,month,date] := day.splitOn "-" | none
  let [hh,mm,ss] := time.splitOn ":" | none
  let y ← fixed year 4
  let m ← fixed month 2
  let d ← fixed date 2
  let h ← fixed hh 2
  let min ← fixed mm 2
  let sec ← fixed ss 2
  guard (0 < y && 0 < m && m ≤ 12 && 0 < d && h < 24 && min < 60 && sec < 60)
  let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let months := [31,if leap then 29 else 28,31,30,31,30,31,31,30,31,30,31]
  guard (d ≤ (← months[m-1]?))
  let prior := y - 1
  let days := 365 * prior + prior / 4 - prior / 100 + prior / 400 +
    (months.take (m-1)).sum + d - 1
  return ((days * 24 + h) * 60 + min) * 60 + sec

/-- For zone-free timestamptz endpoints leave close comparisons open.
An offset of less than a day on either endpoint cannot reverse a gap
of at least two civil days. -/
private def temporalRange (ty : ScalarType) (raw : String) : Bool := Id.run do
  let some single := ty.singleRange? | return false
  let some sub := single.rangeSubtype? | return false
  unless [.date,.timestamp [],.timestampTZ []].contains sub do return false
  let some body := (if single == ty then some raw else stripPair raw "{" "}") | return false
  let s := body.trimAscii.toString
  unless (s.startsWith "(" || s.startsWith "[") && (s.endsWith ")" || s.endsWith "]") do
    return false
  let [a,b] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  let some x := civilSeconds (sub == .date) a | return false
  let some y := civilSeconds (sub == .date) b | return false
  return if sub == .timestampTZ [] then x == y || x + 172800 ≤ y else x ≤ y

/-- format(text, VARIADIC any) returns text. Two SQL identifiers supplied
by the bootstrap role form an ACL grantee and grantor around a nonempty
sequence of distinct privilege letters. -/
private def aclExpression : Advanced.Expr → Bool
  | .call path [.literal (.text pattern),.contextValue grantee,.contextValue grantor] => Id.run do
    unless [grantee,grantor].all (fun x => x == .user || x == .currentUser) do return false
    let ["%I",tail] := pattern.splitOn "=" | return false
    let [mode,"%I"] := tail.splitOn "/" | return false
    return builtinName path == some "format" && !mode.isEmpty && mode.toList.Nodup &&
      mode.toList.all (fun c => "arwdDxtXUCT".toList.contains c)
  | _ => false

private def knownRelation (s : String) := relationNames.contains s

private def registeredType (s : String) : Bool :=
  catalogNames.contains s && s.toList.head?.any Char.isAlpha &&
    s.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_') &&
    !PostgresGrammar.Generated.keywords.any (·.spelling == s)

private def typeField (label schema n : Name) (typeOid baseOid : Nat) (display : String)
    (typmod : Int) (collation : Option Name) : Attribute :=
  ⟨label,schema,n,typeOid,baseOid,typmod,collation,display⟩

private def domain (label n : Name) (e : Advanced.Expr) : Option Attribute := do
  let result := typeField label "information_schema" n
  match n,e with
  | "cardinal_number",.literal (.int k) =>
    guard (k ≤ 2147483647)
    return result 13324 23 "integer" (-1) none
  | "character_data",.literal (.text _) =>
    return result 13327 1043 "character varying" (-1) (some "C")
  | "sql_identifier",.literal (.text _) =>
    return result 13329 19 "name" (-1) (some "C")
  | "time_stamp",.literal (.text raw) =>
    guard (LiteralInput.classify (.timestampTZ [2]) raw == .accepted)
    return result 13335 1184 "timestamp(2) with time zone" 2 none
  | "yes_or_no",.literal (.text raw) =>
    guard (raw == "YES" || raw == "NO")
    return result 13337 1043 "character varying(3)" 7 (some "C")
  | _,_ => none

private def stringInput (t : ScalarType) (e : Advanced.Expr) : Bool :=
  match e with
  | .literal (.text s) => LiteralInput.classify t s == .accepted || temporalRange t s
  | _ => false

private def numericInput (t : ScalarType) (e : Advanced.Expr) : Bool :=
  match e with
  | .literal (.int n) => n ≤ 2147483647 && LiteralInput.classify t (toString n) == .accepted
  | .call path [] => t == .numeric [] && builtinName path == some "pi"
  | _ => stringInput t e

private def cast (label : Name) (t : DataType) (e : Advanced.Expr) : Option Attribute := do
  guard (t.modifiers.isEmpty && !t.name.isArray)
  if let .named (some "information_schema") n := t.name then return ← domain label n e
  if let .named ns _ := t.name then guard (ns.all (· == "pg_catalog"))
  let n := typeNameLabel t.name
  guard (catalogNames.contains n)
  let accept (oid : Nat) (valid : Bool) (display : String := n) (typmod : Int := -1)
      (collation : Option Name := none) : Option Attribute := do
    guard valid
    return typeField label "pg_catalog" n oid oid display typmod collation
  let scalar (ty : ScalarType) := stringInput ty e
  let raw := match e with | .literal (.text s) => some s | _ => none
  match n with
  | "point" => accept 600 (raw.any (geometry .point))
  | "line" => accept 628 (raw.any (geometry .line))
  | "lseg" => accept 601 (raw.any (geometry .lseg))
  | "box" => accept 603 (raw.any (geometry .box))
  | "path" => accept 602 (raw.any (geometry .path))
  | "polygon" => accept 604 (raw.any (geometry .polygon))
  | "circle" => accept 718 (raw.any (geometry .circle))
  | "date" => accept 1082 (scalar .date)
  | "time" => accept 1083 (scalar (.time [])) "time without time zone"
  | "timestamp" => accept 1114 (scalar (.timestamp [])) "timestamp without time zone"
  | "timetz" => accept 1266 (scalar (.timeTZ [])) "time with time zone"
  | "timestamptz" => accept 1184 (scalar (.timestampTZ [])) "timestamp with time zone"
  | "interval" => accept 1186 (t.name == .interval && scalar (.interval []))
  | "json" => accept 114 (scalar .json)
  | "jsonb" => accept 3802 (scalar .jsonb)
  | "jsonpath" => accept 4072 (scalar (.catalogAtom .jsonpath))
  | "inet" => accept 869 (scalar (.catalogAtom .inet))
  | "cidr" => accept 650 (raw.any cidr)
  | "macaddr" => accept 829 (scalar (.catalogAtom .macaddr))
  | "macaddr8" => accept 774 (scalar (.catalogAtom .macaddr8))
  | "int2" => accept 21 (numericInput .smallInt e) "smallint"
  | "int4" => accept 23 (numericInput .int32 e) "integer"
  | "int8" => accept 20 (numericInput .int64 e) "bigint"
  | "float4" => accept 700 (numericInput .real e) "real"
  | "float8" => accept 701 (numericInput .doublePrecision e) "double precision"
  | "numeric" => accept 1700 (t.name == .numeric && numericInput (.numeric []) e)
  | "char" => accept 18 (scalar (.catalogAtom .internalChar)) "\"char\""
  | "bpchar" => accept 1042 (t.name != .char && raw.isSome) n (-1) (some "default")
  | "varchar" => accept 1043 raw.isSome "character varying" (-1) (some "default")
  | "name" => accept 19 raw.isSome n (-1) (some "C")
  | "text" => accept 25 raw.isSome n (-1) (some "default")
  | "bool" => accept 16 (e matches .literal (.bool _)) "boolean"
  | "bytea" => accept 17 (scalar .bytea)
  | "bit" | "varbit" =>
    let .pgScalar (.bitLiteral false bits) [] := e | none
    guard (bits.length ≤ 10485760 && bits.toList.all (fun c => c == '0' || c == '1'))
    if n == "bit" then accept 1560 (t.name == .bit) "bit(1)" 1
    else accept 1562 true "bit varying"
  | "money" => accept 790 (scalar (.catalogAtom .money))
  | "refcursor" => accept 1790 raw.isSome
  | "int2vector" => accept 22 (scalar (.catalogAtom .int2vector))
  | "oidvector" => accept 30 (scalar (.catalogAtom .oidvector))
  | "aclitem" => accept 1033 (aclExpression e)
  | "tsvector" => accept 3614 (scalar (.catalogAtom .tsvector))
  | "tsquery" => accept 3615 (scalar (.catalogAtom .tsquery))
  | "uuid" => accept 2950 (scalar .uuid)
  | "xid8" => accept 5069 (raw.any fun s => (unsigned s 18446744073709551615).isSome)
  | "regclass" => accept 2205 (raw.any knownRelation)
  | "regtype" => accept 2206 (raw.any registeredType)
  | "regrole" => accept 4096 (raw.any roleNames.contains)
  | "oid" =>
    let .cast (.literal (.text rel)) ⟨.named ns "regclass",[]⟩ := e | none
    accept 26 (ns.all (· == "pg_catalog") && knownRelation rel)
  | "tid" => accept 27 (raw.any tidLiteral)
  | "xid" => accept 28 (raw.any fun s => (unsigned s 4294967295).isSome)
  | "cid" => accept 29 (raw.any fun s => (unsigned s 4294967295).isSome)
  | "txid_snapshot" => accept 2970 (raw.any snapshot)
  | "pg_snapshot" => accept 5038 (raw.any snapshot)
  | "pg_lsn" => accept 3220 (scalar (.catalogAtom .pgLsn))
  | "int4range" => accept 3904 (scalar (.catalogAtom .int4range))
  | "int4multirange" => accept 4451 (scalar (.catalogAtom .int4multirange))
  | "int8range" => accept 3926 (scalar (.catalogAtom .int8range))
  | "int8multirange" => accept 4536 (scalar (.catalogAtom .int8multirange))
  | "numrange" => accept 3906 (scalar (.catalogAtom .numrange))
  | "nummultirange" => accept 4532 (scalar (.catalogAtom .nummultirange))
  | "daterange" => accept 3912 (scalar (.catalogAtom .daterange))
  | "datemultirange" => accept 4535 (scalar (.catalogAtom .datemultirange))
  | "tsrange" => accept 3908 (scalar (.catalogAtom .tsrange))
  | "tsmultirange" => accept 4533 (scalar (.catalogAtom .tsmultirange))
  | "tstzrange" => accept 3910 (scalar (.catalogAtom .tstzrange))
  | "tstzmultirange" => accept 4534 (scalar (.catalogAtom .tstzmultirange))
  | _ => none

def item : Advanced.SelectItem → Option Attribute
  | .expression (.cast arg target) alias => cast (outputName (.cast arg target) alias) target arg
  | _ => none

def describe (s : Advanced.Select) : Option (List Attribute) := do
  guard (s.source.isNone && s.whereClause.isNone && !s.distinct && s.distinctOn.isEmpty &&
    s.groupBy.isEmpty && s.having.isNone && !s.items.isEmpty && s.items.length ≤ 1600)
  s.items.mapM item

/-- The snapshot reader coalesces equal adjacent XIDs, but rejects
descending members and values outside the half-open horizon. -/
private def snapshotViolation (s : String) : Option Bool := do
  let [xmin,xmax,xip] := s.splitOn ":" | none
  let xid := (unsigned · 9223372036854775807)
  let lo ← xid xmin
  let hi ← xid xmax
  guard (0 < lo && 0 < hi && xip.length ≤ 4096)
  if xip.isEmpty then return hi < lo
  let xs ← (xip.splitOn ",").mapM xid
  let mut prev := lo
  for v in xs do
    if v < prev || hi ≤ v then return true
    prev := v
  return false

/-- Refute a closed input using a violated PostgreSQL precondition,
never by negating a partial recognizer. In particular a missing regtype
must be a bare non-keyword type name, not an OID or grammar alias. -/
private def rejectedInput (n raw : String) : Option String := do
  let s := raw.trimAscii.toString
  match n with
  | "line" =>
    let [p,q] ← points s | none
    guard (p == q)
  | "circle" =>
    let [x,y,r] := s.splitOn "," | none
    guard ((coordinate x).isSome && (coordinate y).isSome && (coordinate r).any (· < 0))
  | "cidr" =>
    let [addr,mask] := s.splitOn "/" | none
    let bits ← unsigned mask 32
    let octets ← (addr.splitOn ".").mapM (unsigned · 255)
    let value := octets.foldl (fun acc k => acc * 256 + k) 0
    guard (octets.length == 4 && value % 2^(32-bits) != 0)
  | "txid_snapshot" | "pg_snapshot" => guard (← snapshotViolation raw)
  | "pg_lsn" => guard (!raw.contains '/')
  | "regtype" =>
    guard (TableNamespace.idOK s && s.toList.head?.any Char.isAlpha &&
      s.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_') &&
      !PostgresGrammar.Generated.keywords.any (·.spelling == s) && hasType? none s == some false)
    return "42704"
  | "daterange" | "tsrange" =>
    guard ((s.startsWith "(" || s.startsWith "[") && (s.endsWith ")" || s.endsWith "]"))
    let [l,h] := ((s.drop 1).dropEnd 1).toString.splitOn "," | none
    let seconds := civilSeconds (n == "daterange")
    guard ((← seconds l) > (← seconds h))
    return "22000"
  | "int2vector" | "oidvector" | "int4range" | "int8range" | "numrange" =>
    let t ← concreteType ⟨.named (some "pg_catalog") n,[]⟩
    let .refused code := LiteralInput.classify t raw | none
    return code
  | _ => none
  return "22P02"

/-- Analyze an isolated SELECT target list in lexical order. Cross
only successfully checked scalar casts. Later target names and storage
options are checked after input conversion. -/
def inputFailure (q : Advanced.Query) : Option String := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}} && s.items.length ≤ 1600)
  for i in s.items do
    let .expression (.cast (.literal (.text raw)) ⟨.named ns n,[]⟩) alias := i | none
    guard (alias.all TableNamespace.idOK && ns.all (· == "pg_catalog"))
    if let some code := rejectedInput n raw then return code
    guard ((item i).isSome)
  none

end SQLean.InitialCatalog.DescribedLiterals
