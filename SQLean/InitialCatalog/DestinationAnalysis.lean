import SQLean.InitialCatalog.Transfer
import SQLean.InitialCatalog.Settings
import SQLean.InitialCatalog.SeriesPopulation

/-! Fresh CTAS, including the different work done by EXPLAIN, planning,
destination registration and row production. The descriptor records declared
types and physical typmods, independent of the SELECT protocol descriptor. -/
namespace SQLean.InitialCatalog.DestinationAnalysis
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-destination-analysis-v0.1"

def conditions := ["PostgreSQL 16.15 bootstrap role sqlean_test, stock roles, C locale, UTF8 and default heap. Destination descriptors and first errors assume normal resources. Row values, external effects and a reusable catalog successor are outside this check."]

structure Field where
  name : Name
  sqlType : String
  modifier : Int := -1
  collation : Option Name := none
  deriving Lean.ToJson

structure Descriptor where
  schema : Name
  name : Name
  fields : List Field
  withData : Bool
  deriving Lean.ToJson

inductive Verdict where
  | registration (table : Descriptor)
  | explanation (created : Option Descriptor)
  | failure (code : String)

private abbrev Outcome := Except String (List Field)

private def simpleName (s : String) :=
  TableNamespace.idOK s && s.toList.head?.any Char.isAlpha &&
    s.toList.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

private def decimal (s : String) (limit : Nat) : Option Nat := do
  guard (s.length ≤ 20)
  let n ← s.toNat?
  guard (toString n == s && n ≤ limit)
  return n

/-- The upper horizon is exclusive. Adjacent duplicate XIDs coalesce. -/
private def snapshot (s : String) : Option Bool := do
  let [lo,hi,ids] := s.splitOn ":" | none
  let xid := (decimal · 9223372036854775807)
  let l ← xid lo
  let h ← xid hi
  guard (0 < l && l ≤ h && !ids.isEmpty && ids.length ≤ 4096)
  let members ← (ids.splitOn ",").mapM xid
  return members.all (fun n => l ≤ n && n < h) && decide (members.Pairwise (· ≤ ·))

/-- Short IPv4 network addresses have implicit zero trailing octets.
Check host bits even when the mask terminates inside a written octet. -/
private def cidr (s : String) : Option Bool := do
  let [addr,mask] := s.splitOn "/" | none
  let bits ← decimal mask 32
  let octets ← (addr.splitOn ".").mapM (decimal · 255)
  guard (0 < octets.length && octets.length < 4)
  let value := octets.foldl (fun a b => a * 256 + b) 0
  return value * 256^(4-octets.length) % 2^(32-bits) == 0

private def nonexistentDate (s : String) : Bool := Id.run do
  unless (s.startsWith "[" || s.startsWith "(") && (s.endsWith "]" || s.endsWith ")") do return false
  let [a,b] := ((s.drop 1).dropEnd 1).toString.splitOn "," | return false
  unless LiteralInput.classify .date b == .accepted do return false
  let [yyyy,"02","29"] := a.splitOn "-" | return false
  let some year := yyyy.toNat? | return false
  return yyyy.length == 4 && year > 0 && (year % 4 != 0 || (year % 100 == 0 && year % 400 != 0))

private def castInput (e : Advanced.Expr) (data : Bool) : Option Outcome := do
  let .cast arg ⟨.named ns ty,[]⟩ := e | none
  let field : Field := {name := ty, sqlType := ty}
  if ns == some "information_schema" then
    guard (ty == "yes_or_no" && !data && (arg matches .literal (.text _)))
    return .ok [{field with collation := some "C"}]
  guard (ns.all (· == "pg_catalog"))
  if let .call path [.literal (.text fmt),.contextValue who,.literal (.text role)] := arg then
    guard (ty == "aclitem" && data && builtinName path == some "format" &&
      (who == .user || who == .currentUser) && fmt == "%I=r/%I" && simpleName role &&
      !(roleNames.contains role))
    return .error "42704"
  let .literal (.text raw) := arg | none
  match ty with
  | "pg_snapshot" | "cidr" =>
    let accepted ← if ty == "cidr" then cidr raw else snapshot raw
    return if accepted then .ok [field] else .error "22P02"
  | "regtype" =>
    if ["timestamp","time","integer","boolean","smallint","bigint"].contains raw then
      return .ok [field]
    let [schema,n] := raw.splitOn "." | none
    guard (simpleName schema && simpleName n && unknownSchema schema &&
      !PostgresGrammar.Generated.keywords.any (fun k => [schema,n].contains k.spelling))
    return .error "3F000"
  | "daterange" =>
    guard (nonexistentDate raw)
    return .error "22008"
  | _ => none

private def fixedChar (q : Advanced.Query) : Option Nat := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}})
  let [.expression (.cast (.literal (.text _)) ⟨.char,[w]⟩) none] := s.items | none
  guard (0 < w && w ≤ 10485760)
  return w

private def random : Advanced.SelectItem → Bool
  | .expression (.call p []) none => builtinName p == some "random"
  | _ => false

private def int4 (n : Nat) : Bool := decide (n ≤ 2147483647)

private def bounds (path : List Name) (args : List Advanced.Expr) : Bool :=
  SetReturningContract.series path && (args matches [.literal (.int _),.literal (.int _)]) &&
    args.all fun | .literal (.int n) => int4 n | _ => false

private def generate : Advanced.SelectItem → Option Field
  | .expression (.call p args) alias => do
    guard (bounds p args)
    return {name := alias.getD "generate_series", sqlType := "int4"}
  | _ => none

private def sourceField : Advanced.From → Option Field
  | .rangeFunction (.call p args) (some n) [] false false => do
    guard (bounds p args)
    return {name := n, sqlType := "int4"}
  | _ => none

/-- Resolve a single series before evaluating it. Zero steps raise at
execution, after lookup and validation of the destination column names. -/
private def range (s : Advanced.Select) (data : Bool) : Option Outcome := do
  let some (.rangeFunction (.call p args) alias names false ord) := s.source | none
  guard (SetReturningContract.series p && alias.all TableNamespace.idOK && names.all TableNamespace.idOK)
  let rel := alias.getD "generate_series"
  let column := names.headD rel
  if ord then
    guard (s.items == [.all none none] && bounds p args && s.whereClause.isNone)
    let scope ← seriesScope? .int32 alias names true
    let [a,b] := scope.output | none
    return .ok [⟨a.name,"int4",-1,none⟩,⟨b.name,"int8",-1,none⟩]
  guard (names.length ≤ 1)
  if let [.cast (.literal (.int n)) ⟨.bigInt,[]⟩,.literal (.int k)] := args then
    guard (int4 n && int4 k && s.whereClause.isNone &&
      s.items == [.expression (.column none column none) none])
    return .ok [{name := column, sqlType := "int8"}]
  let zero := args matches [_,_,.literal (.int 0)]
  guard ((args.length == 2 || zero) && bounds p (args.take 2))
  let value := Advanced.Expr.column none column none
  if let some cond := s.whereClause then
    match cond with
    | .binary .gt e (.literal (.int n)) => guard (e == value && int4 n)
    | .binary .eq (.binary .mod e (.literal (.int n))) (.literal (.int k)) =>
      guard (e == value && n > 0 && int4 n && int4 k)
    | _ => none
  if s.items.all random && !s.items.isEmpty then
    guard (s.items.length ≤ 1600)
    if s.items.length > 1 then return .error "42701"
    if data && zero then return .error "22023"
    return .ok [{name := "random",sqlType := "float8"}]
  let [.expression e label] := s.items | none
  if let .column ns x none := e then
    guard (TableNamespace.idOK x && ns.all TableNamespace.idOK)
    if ns.any (· != rel) then return .error "42P01"
    if x != column then
      guard (ns.isSome || x != rel)
      return .error "42703"
    guard (label.all (fun n => TableNamespace.idOK n && DDLContract.userColumn n))
    if data && zero then return .error "22023"
    return .ok [{name := label.getD x, sqlType := "int4"}]
  let .call f [.cast (.column ns x none) ⟨.text,[]⟩,.literal (.int k)] := e | none
  guard (builtinName f == some "repeat" && ns.all (· == rel) && x == column && int4 k &&
    s.whereClause.isNone && !zero)
  -- A descriptor does not require constructing a possibly oversized text datum.
  return .ok [{name := label.getD "repeat",sqlType := "text",collation := some "default"}]

private def source (q : Advanced.Query) (data : Bool) : Option Outcome := do
  guard (q == {body := q.body})
  if let .set .union true l r := q.body then
    let n ← fixedChar l
    guard (!data && n == (← fixedChar r))
    return .ok [⟨"bpchar","bpchar",Int.ofNat (n + 4),some "default"⟩]
  let .select s := q.body | none
  guard (s == {items := s.items, source := s.source, whereClause := s.whereClause})
  if let some (.join .cross l r sep) := s.source then
    guard (sep matches .none | .comma)
    guard (s.whereClause.isNone && s.items == [.all none none])
    let a ← sourceField l
    let b ← sourceField r
    guard (a.name != b.name)
    return .ok [a,b]
  if s.source.isSome then return ← range s data
  if s.whereClause.isNone && !s.items.isEmpty then
    if let some fields := s.items.mapM generate then return .ok fields
  let [item@(.expression e label)] := s.items | none
  if let some cond := s.whereClause then
    let .binary .eq (.literal (.int x)) (.literal (.int y)) := cond | none
    guard (data && int4 x && int4 y)
  if let .binary op (.literal (.int x)) (.literal (.int y)) := e then
    guard (data && int4 x && int4 y)
    if op == .add && !int4 (x+y) then return .error "22003"
    if op == .div && y == 0 then return .error "22012"
  guard (label.isNone && s.whereClause.isNone)
  if random item then return .ok [{name := "random", sqlType := "float8"}]
  castInput e data

private def temporary (c : QueryInto) : Option Descriptor := do
  let d := c.destination
  let n := d.target.name
  guard (!c.materialized && c.withData && c.innerInto.isNone &&
    d == ⟨⟨n,none,none⟩,.temporary,false,[],none,[],false,none,none⟩)
  let .select s := c.query.body | none
  guard (c.query == {body := .select {items := [.expression (.column none "oid" none) none], source := s.source,whereClause := s.whereClause}})
  let some (.table "pg_class" none [] ns) := s.source | none
  let some (.regex (.column none "relname" none) (.literal (.text pattern)) false false) := s.whereClause | none
  guard (ns.all (· == "pg_catalog") && pattern.startsWith "[" && pattern.endsWith "]" &&
    pattern.length > 2 && pattern.length < 64 &&
    ((pattern.drop 1).dropEnd 1).toString.toList.all fun c => c.toNat < 128 && c.isAlphanum)
  return ⟨"pg_temp",n,[⟨"oid","oid",-1,none⟩],true⟩

private def fresh (n : Name) :=
  TableNamespace.idOK ("_" ++ n) && TableNamespace.idOK n &&
    !relationNames.contains n && !catalogNames.contains n && !catalogNames.contains ("_" ++ n)

private def analyze (cmd : Advanced.Statement) : Option Verdict := do
  if let .queryInto c := cmd then
    guard (fresh c.destination.target.name)
    return .registration (← temporary c)
  let (ddl,options) ← match cmd with
    | .materialization d => some (d,none)
    | .explainCommand opts (.materialization d) => some (d,some opts)
    | _ => none
  let .create mv false ns n [] q data := ddl | none
  guard (ns.all (· == "public") && fresh n)
  if mv then
    guard (options == some [] && data)
    let .select s := q.body | none
    guard (q == {body := .select {items := s.items}} && !s.items.isEmpty && s.items.all (generate · |>.isSome))
  if let some opts := options then
    guard ((opts.isEmpty || opts == [.setting "analyze" .omitted]) && data &&
      decide (ExplainContract.OptionsValid opts))
    if opts.isEmpty && !mv then
      let .select s := q.body | none
      guard (s.source.isNone && (s.items matches [.expression (.binary .div ..) _]))
  match ← source q data with
  | .error code => return .failure code
  | .ok fields =>
    guard (fields.length ≤ 1600 && (fields.map Field.name).Nodup &&
      fields.all (fun f => TableNamespace.idOK f.name && DDLContract.userColumn f.name))
    let table : Descriptor := ⟨"public",n,fields,data⟩
    if let some opts := options then
      return .explanation (if opts.isEmpty then none else some table)
    return .registration table

structure Certificate (cmd : Advanced.Statement) where
  verdict : Verdict
  checked : analyze cmd = some verdict

def check (cmd : Advanced.Statement) : Option (Certificate cmd) :=
  match h : analyze cmd with
  | none => none
  | some v => some ⟨v,h⟩

theorem Certificate.unique {cmd : Advanced.Statement} (a b : Certificate cmd) : a.verdict = b.verdict :=
  Option.some.inj (a.checked.symm.trans b.checked)

end SQLean.InitialCatalog.DestinationAnalysis
