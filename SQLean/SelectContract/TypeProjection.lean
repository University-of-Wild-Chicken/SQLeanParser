import SQLean.SelectContract.ExtensionProjection

/-! Single-column named casts. A typed binding describes the input procedure,
not just a type spelling. An input outside a modeled grammar is distinguished
from a modeled error, and no search-path facts are inferred from empty tables. -/
namespace SQLean.SelectContract.TypeProjection
open Advanced
open Lean (Json toJson)

inductive Kind where
  | cube | seg | ltree | lquery | ltxtquery | hstore | queryInt
  | ean13 | isbn | isbn13 | ismn | ismn13 | issn | issn13 | upc
  | textRange | textMulti
  deriving Repr, Inhabited, DecidableEq, BEq

def stock : Name → Option Kind
  | "cube" => some .cube | "seg" => some .seg | "hstore" => some .hstore
  | "ltree" => some .ltree | "lquery" => some .lquery | "ltxtquery" => some .ltxtquery
  | "query_int" => some .queryInt
  | "ean13" => some .ean13 | "isbn" => some .isbn | "isbn13" => some .isbn13
  | "ismn" => some .ismn | "ismn13" => some .ismn13
  | "issn" => some .issn | "issn13" => some .issn13 | "upc" => some .upc
  | "textrange" => some .textRange | "textmultirange" => some .textMulti
  | _ => none

def Kind.extension : Kind → Option String
  | .cube => some "cube" | .seg => some "seg" | .hstore => some "hstore"
  | .ltree | .lquery | .ltxtquery => some "ltree"
  | .queryInt => some "intarray"
  | .textRange | .textMulti => none
  | _ => some "isn"

def Kind.input (target : Name) : Kind → String
  | .ltxtquery => "ltxtq_in" | .queryInt => "bqarr_in"
  | .textRange => "range_in" | .textMulti => "multirange_in"
  | _ => target ++ "_in"

private def trim (s : String) := s.trimAscii.toString
private def digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit
private def unsigned (s : String) :=
  if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s

private def unwrap (l r s : String) : Option String := do
  guard (s.startsWith l && s.endsWith r && l.length + r.length ≤ s.length)
  return ((s.drop l.length).dropEnd r.length).toString

inductive Fault where
  | syntaxError | format | magnitude | reversed | rangeOrder | count | length | cast | outside
  deriving Repr, DecidableEq

def Fault.state : Fault → Option String
  | .syntaxError => some "42601" | .format => some "22P02" | .magnitude => some "22003"
  | .reversed => some "22023" | .rangeOrder => some "22000" | .count => some "54000"
  | .length => some "42622" | .cast => some "42846"
  | .outside => none

private abbrev Check := Except Fault Unit

private def demand (p : Bool) (reason : Fault := .outside) : Check :=
  if p then pure () else throw reason

/-- Finite decimal literals in a common unit of 10^-40. Bounds keep every
nonzero admitted value in the normal range of both float4 and float8.
Only isolated exponents far outside both formats prove a magnitude error. -/
private def decimal (seg solo : Bool) (s : String) : Except Fault Int := do
  let bad := if seg then Fault.syntaxError else .format
  let s := trim s
  let (base,power) ← match (unsigned s).toLower.splitOn "e" with
    | [b] => pure (b,(0 : Int))
    | [b,e] => do
      let ds := unsigned e
      demand (digits ds) bad
      demand (ds.length ≤ 4)
      let n := Int.ofNat (ds.toNat?.getD 0)
      pure (b,if e.startsWith "-" then -n else n)
    | _ => throw bad
  let (whole,frac) ← match base.splitOn "." with
    | [n] => pure (n,"")
    | [n,f] => do
      demand (!seg || !n.isEmpty && !f.isEmpty) bad
      pure (n,f)
    | _ => throw bad
  demand (digits (whole ++ frac)) bad
  let reduced := frac.toList.reverse.dropWhile (· == '0')
  demand (whole.length ≤ 12 && reduced.length ≤ 20)
  let value := ((whole ++ String.ofList reduced.reverse).toNat?).getD 0
  if solo && value != 0 && power.natAbs ≥ 500 then throw .magnitude
  demand (power.natAbs ≤ 12)
  let scaled := value * 10 ^ ((power + 40).toNat - reduced.length)
  return if s.startsWith "-" then -Int.ofNat scaled else Int.ofNat scaled

private def endpoint (s : String) : Except Fault Int := do
  let s := trim s
  let marked := ["~","<",">"].any (fun m => s.startsWith m)
  decimal true false (if marked then (s.drop 1).toString else s)

-- If a malformed compound input contains a token that could overflow,
-- its conversion may report 22003 before the grammar reports bad syntax.
-- Leave that race unresolved. An intact scalar is handled separately.
private def safeTokens (s : String) : Bool := Id.run do
  let mut width := 0
  for c in s.toList do
    width := if c.isDigit then width + 1 else 0
    if width > 20 then return false
  return (s.toLower.splitOn "e").tail.all fun tail =>
    ((unsigned tail).toList.takeWhile Char.isDigit).length ≤ 1

private def numeric (seg : Bool) (s : String) : Check := do
  if safeTokens s then return
  match decimal seg true s with
  | .ok _ => return
  | .error .magnitude => throw .magnitude
  | _ => throw .outside

private def segment (s : String) : Check := do
  -- Unrecognized units and uncertainty notations are left to the server.
  demand (s.toList.all fun c => c.isAlphanum || " .+-~<>()".toList.contains c)
  demand (!s.toLower.contains "inf" && !s.toLower.contains "nan")
  numeric true s
  match s.splitOn "(+-)" with
  | [v,delta] =>
    let _ ← endpoint v
    demand (!["~","<",">"].any (fun m => (trim delta).startsWith m))
    let d ← decimal true false delta
    demand (d ≥ 0)
  | [_] =>
    let sep := if s.contains "..." then "..." else ".."
    match s.splitOn sep with
    | [single] =>
      if ["~","<",">"].any (fun m => (trim single).startsWith m) then
        let _ ← endpoint single
      else
        let _ ← decimal true true single
    | [l,r] =>
      if (trim l).isEmpty then
        let _ ← endpoint r
      else if (trim r).isEmpty then
        let _ ← endpoint l
      else
        let a ← endpoint l
        let b ← endpoint r
        -- Rounding to float4 is monotone. Only reverse small integers
        -- are rejected, since nearby decimals may round to equality.
        let unit := (10 : Int)^40
        if a > b then
          demand (a % unit == 0 && b % unit == 0 && a.natAbs ≤ 10^46 && b.natAbs ≤ 10^46)
          throw .reversed
    | _ => throw .syntaxError
  | _ => throw .outside

private def dimensions (s : String) : Except Fault Nat := do
  if (trim s).isEmpty then return 0
  let coords := s.splitOn ","
  demand (coords.length ≤ 100) .format
  for item in coords do
    let n := (trim item).toLower
    if n != "nan" && !["inf","infinity"].contains (unsigned n) then
      let _ ← decimal false false n
  return coords.length

private def cubeInput (s : String) : Check := do
  demand (s.toList.all fun c => c.isAlphanum || " ()[],.+-".toList.contains c)
  numeric false s
  let s := trim s
  demand (!s.isEmpty) .format
  let bracket := unwrap "[" "]" s
  let some pair := unwrap "(" ")" (trim (bracket.getD s)) | do
    demand bracket.isNone .format
    let _ ← dimensions s
    return
  match pair.splitOn ")" with
  | [p] =>
    demand bracket.isNone .format
    let _ ← dimensions p
  | [p,q] =>
    let rest := trim q
    demand (rest.startsWith ",") .format
    let next := trim (rest.drop 1).toString
    demand (next.startsWith "(") .format
    let a ← dimensions p
    let b ← dimensions (next.drop 1).toString
    demand (a == b) .format
  | _ => throw .format

private def labelChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

private def tree (s : String) : Check := do
  if s.isEmpty then return
  demand (s.toList.all fun c => c == '.' || labelChar c)
  for part in s.splitOn "." do
    demand (!part.isEmpty) .syntaxError
    demand (part.length ≤ 1000) .length

private def repeatBounds (s : String) : Check := do
  let (lo,hi) ← match s.splitOn "," with
    | [n] => do
      demand (digits n)
      pure (n,n)
    | [l,h] => pure (l,h)
    | _ => throw .outside
  for part in [lo,hi] do
    demand (part.isEmpty || digits part && part.length ≤ 6)
    demand (part.toNat?.getD 0 ≤ 65535) .count
  demand (lo.toNat?.getD 0 ≤ hi.toNat?.getD 65535) .syntaxError

private def query (s : String) : Check := do
  demand (s.utf8ByteSize ≤ 512)
  if ExtensionProjection.inputOK .lquery (s.replace "-" "_") then return
  if let some bounds := unwrap "*{" "}" s then return ← repeatBounds bounds
  -- Within this alphabet, an absent label or an initial modifier
  -- cannot be salvaged by another part of the query.
  demand (s.toList.all fun c => labelChar c || ".!|@*%".toList.contains c)
  for level in s.splitOn "." do
    if level.isEmpty || level == "!" then throw .syntaxError
    for variant in level.splitOn "|" do
      if variant.startsWith "@" then throw .syntaxError
  throw .outside

/-- The intarray input grammar alternates operands and binary operators.
A left parenthesis begins a new operand and a closing one must have a
corresponding opener. No values are evaluated. -/
private def integerQuery (s : String) : Check := do
  demand (s.length ≤ 30)
  -- Bound all precedence-stack entries, including pending unary operators.
  demand ((s.toList.filter (fun c => ['!','&','|'].contains c)).length ≤ 16)
  let mut needValue := true
  let mut depth := 0
  let mut width := 0
  for c in s.toList do
    if c.isDigit then
      demand ((needValue || width != 0) && width < 9)
      width := width + 1
      needValue := false
    else
      width := 0
      if c == ' ' then continue
      if needValue then
        demand (c == '!' || c == '(')
        if c == '(' then depth := depth + 1
      else if c == ')' then
        demand (depth > 0)
        depth := depth - 1
      else
        demand (c == '|' || c == '&')
        needValue := true
  demand (!needValue && depth == 0)

private def atom (key : Bool) (s : String) : Check := do
  let s := trim s
  demand (!s.isEmpty) .syntaxError
  let quoted := unwrap "\"" "\"" s
  if s == "\"" then throw .syntaxError
  let mut escape := false
  for c in (quoted.getD s).toList do
    if escape then escape := false
    else if c == '\\' then escape := true
    else demand (labelChar c || quoted.isSome && c != '"' ||
      !key && !s.startsWith "\"" && ['=','>','"'].contains c)
  demand (!escape)

private def hstoreInput (s : String) : Check := do
  if (trim s).isEmpty then return
  -- Split only at unescaped, unquoted commas. A quoted region can also
  -- contain =>, so multiple candidate separators are outside this rule.
  let pairs := s.splitOn ","
  if pairs.length > 1 then
    demand (!s.contains '\\' && pairs.all (fun p => (p.toList.filter (· == '"')).length % 2 == 0))
  for pair in pairs do
    let [k,v] := pair.splitOn "=>" | throw .outside
    -- The first comma after => can be part of an unquoted value.
    demand (!(trim v).isEmpty || pairs.length == 1)
    atom true k
    atom false v

private def eanSum (s : String) : Nat :=
  s.toList.zipIdx.foldl (fun n (c,i) => n + (c.toNat - '0'.toNat) * (if i%2 == 0 then 1 else 3)) 0

private def modEleven (s : String) : Bool :=
  s.toList.zipIdx.foldl (fun n (c,i) => n + (c.toNat - '0'.toNat) * (s.length - i)) 0 % 11 == 0

/-- Enforce the strict check-digit mode. EAN-13 prefixes separate the
book, music, periodical and zero-prefixed UPC namespaces. -/
private def publication (kind : Kind) (s : String) : Check := do
  demand (!s.toList.any fun c => c.isAlpha && !['M','m','X','x'].contains c) .format
  if s.length == 10 && s.startsWith "M" && [.ismn,.ismn13].contains kind then
    let body := (s.drop 1).toString
    demand (digits body)
    demand (eanSum ("9790" ++ body) % 10 == 0) .format
    return
  demand (digits s)
  if s.length == 10 && [.isbn,.isbn13].contains kind ||
     s.length == 8 && [.issn,.issn13].contains kind then
    demand (modEleven s) .format
    return
  demand (s.length == 13)
  demand (eanSum s % 10 == 0) .format
  let book := s.startsWith "978" || s.startsWith "979" && !s.startsWith "9790"
  demand (match kind with
    | .ean13 => true
    | .isbn | .isbn13 => book
    | .ismn | .ismn13 => s.startsWith "9790"
    | .issn | .issn13 => s.startsWith "977"
    | .upc => s.startsWith "0"
    | _ => false) .format

/-- A delimiter outside quotes ends the current bound. An omitted bound
has no value. In particular an explicitly quoted empty string is finite. -/
private def bound (s : String) (lower : Bool) : Except Fault (Option String × String) := do
  let mut quoted := false
  let mut escaped := false
  let mut doubled := false
  let mut out := ""
  let mut rest := s.toList
  for i in [:s.length] do
    let c :: tail := rest | throw .outside
    rest := tail
    if escaped || doubled then
      demand (c == '\\' || c == '"')
      escaped := false
      doubled := false
      out := out.push c
    else if c == '\\' then escaped := true
    else if c == '"' then
      if quoted && tail.head? == some '"' then doubled := true
      else quoted := !quoted
    else if !quoted && [',',')',']'].contains c then
      demand (lower == (c == ',')) .format
      return (if i == 0 then none else some out,String.ofList tail)
    else out := out.push c
  throw .format

private def readRange (input : String) : Except Fault (Bool × String) := do
  let s := trim input
  if s.toLower.startsWith "empty" then return (true,(s.drop 5).toString)
  demand (s.startsWith "(" || s.startsWith "[") .format
  let (l,tail) ← bound (s.drop 1).toString true
  let (r,rest) ← bound tail false
  return (l.all (fun a => r.all (fun b => a ≤ b)),rest)

/-- PostgreSQL's text B-tree ordering under C collation on the admitted
printable ASCII alphabet. Multiranges do not require disjoint input.
Their normalization is immaterial for the type of the projected value. -/
private def rangeInput (multi : Bool) (s : String) : Check := do
  demand (s.utf8ByteSize ≤ 512 && s.toList.all (fun c => ' ' ≤ c && c ≤ '~'))
  if !multi then
    let (ordered,tail) ← readRange s
    demand (trim tail).isEmpty .format
    demand ordered .rangeOrder
    return
  let s := trim s
  demand (s.startsWith "{") .format
  let mut rest := trim (s.drop 1).toString
  if rest == "}" then return
  for _ in [:s.length] do
    let (ordered,tail) ← readRange rest
    let next := trim tail
    if !ordered then
      demand (next == "}")
      throw .rangeOrder
    if next == "}" then return
    demand (next.startsWith ",") .format
    rest := trim (next.drop 1).toString
  throw .outside

inductive Input where
  | unknown (s : String)
  | bigint (n : Int)
  deriving Repr, DecidableEq

def Kind.convert (t : Kind) (input : Input) : Except Fault Unit := do
  match input with
  | .unknown s =>
    demand (s.utf8ByteSize ≤ 4096 && !s.toList.contains '\u0000')
    match t with
    | .seg => segment s
    | .cube => cubeInput s
    | .hstore => hstoreInput s
    | .ltree => tree s
    | .lquery => query s
    | .ltxtquery => demand (ExtensionProjection.inputOK .ltxtquery (s.replace "-" "_"))
    | .queryInt => integerQuery s
    | .textRange => rangeInput false s
    | .textMulti => rangeInput true s
    | _ => publication t s
  | .bigint n =>
    demand (t.extension == some "isn" && 2147483647 < n && n ≤ 9223372036854775807)
    throw .cast

structure Projection where
  target : Name
  label : Name
  input : Input
  deriving Repr, DecidableEq

def project : Advanced.Query → Option Projection
  | ⟨.select ⟨[.expression (.cast arg ⟨.named none name,[]⟩) alias],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => do
    guard (alias.all TableNamespace.idOK)
    let input ← match arg with
      | .literal (.text s) => some (Input.unknown s)
      | .literal (.int n) => some (Input.bigint n)
      | _ => none
    return ⟨name,alias.getD name,input⟩
  | _ => none

inductive Decision where
  | column (name type : Name)
  | invalid (state : String)
  deriving Repr, DecidableEq

def Projection.evaluate (p : Projection) (t : Kind) : Option Decision := do
  match t.convert p.input with
  | .ok () => return .column p.label p.target
  | .error f => return .invalid (← f.state)

/-- A binding includes the exact input procedure and, for ISN, the absence
of a bigint cast. Other bindings are not presumed to behave like stock. -/
abbrev Catalog := Name → Option Kind

inductive Analysis (env : Catalog) (q : Advanced.Query) : Decision → Prop where
  | accepted (shape : project q = some p) (binding : env p.target = some t)
      (input : t.convert p.input = .ok ()) : Analysis env q (.column p.label p.target)
  | rejected (shape : project q = some p) (binding : env p.target = some t)
      (failure : t.convert p.input = .error f) (code : f.state = some state) :
      Analysis env q (.invalid state)

theorem analysis_iff {env : Catalog} {q : Advanced.Query} {p : Projection} {t : Kind}
    (shape : project q = some p) (lookup : env p.target = some t) :
    Analysis env q d ↔ p.evaluate t = some d := by
  constructor
  · intro derivation
    cases derivation with
    | accepted s b input =>
      cases Option.some.inj (s.symm.trans shape)
      cases Option.some.inj (b.symm.trans lookup)
      simp [Projection.evaluate, input]
    | rejected s b failure code =>
      cases Option.some.inj (s.symm.trans shape)
      cases Option.some.inj (b.symm.trans lookup)
      simp [Projection.evaluate, failure, code]
  · cases h : t.convert p.input with
    | ok u =>
      cases u
      simp [Projection.evaluate, h]
      rintro rfl
      exact .accepted shape lookup h
    | error f =>
      cases code : f.state with
      | none => simp [Projection.evaluate, h, code]
      | some state =>
        simp [Projection.evaluate, h, code]
        rintro rfl
        exact .rejected shape lookup h code

structure Plan (q : Advanced.Query) where
  projection : Projection
  kind : Kind
  decision : Decision
  shape : project q = some projection
  selected : stock projection.target = some kind
  checked : projection.evaluate kind = some decision

theorem Plan.transfer (p : Plan q) (binding : env p.projection.target = some p.kind) :
    Analysis env q d ↔ d = p.decision := by
  rw [analysis_iff p.shape binding, p.checked]
  exact ⟨fun e => (Option.some.inj e).symm, fun e => by rw [e]⟩

theorem Plan.inhabited (p : Plan q) : Analysis stock q p.decision :=
  (p.transfer p.selected).mpr rfl

theorem Plan.refutation (p : Plan q) (binding : env p.projection.target = some p.kind)
    (rejected : p.decision = .invalid state) : ¬ Analysis env q (.column n t) := by
  rw [p.transfer binding, rejected]
  simp

theorem Plan.missing (p : Plan q) (missing : env p.projection.target = none) :
    ¬ Analysis env q d := by
  intro h
  cases h with
  | accepted s b _ | rejected s b _ _ =>
    cases Option.some.inj (s.symm.trans p.shape)
    cases b.symm.trans missing

structure Certificate (src : String) (q : Advanced.Query) where
  isolated : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  plan : Plan q

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  match shape : project q with
  | some p =>
    match lookup : stock p.target with
    | some t =>
      match result : p.evaluate t with
      | some d =>
        if isolated : IndexContract.Lookup.compact src then
          match empty : Advanced.decodeCatalogJson src with
          | .ok [] => return ⟨isolated,empty,⟨p,t,d,shape,lookup,result⟩⟩
          | _ => none
        none
      | none => none
    | none => none
  | none => none

def conditions := [
  "PostgreSQL 16.15 with UTF8, standard string literals and pg_catalog then public. The target resolves to the specified public type with its stock input function and casts, without shadowing, hooks or concurrent DDL.",
  "For extension types the indicated stock extension is installed in public and ISN uses strict checking. For ranges public.textrange has subtype text, C collation and stock text_ops with linked public.textmultirange and no custom canonicalizer.",
  "This decision covers parse analysis of the direct literal cast. Execution, privileges and resource exhaustion remain external."]

def profileName := "sqlean-pg16-type-projection-v0.1"

def message (state : String) := match state with
  | "22003" => "Numeric literal is out of range for a coordinate"
  | "22023" => "Segment endpoints are reversed"
  | "22000" => "Range lower bound exceeds its upper bound"
  | "54000" => "Repetition count exceeds the lquery limit"
  | "42622" => "An ltree label exceeds the character limit"
  | "42846" => "The required cast from bigint is unavailable"
  | _ => "Invalid literal for the required PostgreSQL input procedure"

def Certificate.issue (c : Certificate src q) : Option String :=
  match c.plan.decision with
  | .column .. => none
  | .invalid state => some state

def Certificate.columnJson (c : Certificate src q) : Json :=
  match c.plan.decision with
  | .column n t => Json.mkObj [("name",toJson n),("type",toJson t),("nullable",toJson false)]
  | .invalid _ => Json.null

def Certificate.collation (_ : Certificate src q) : Option String := none

def Certificate.json (c : Certificate src q) : Json :=
  let p := c.plan.projection
  let kind := c.plan.kind
  let srcType := match p.input with | .unknown _ => "unknown" | .bigint _ => "int8"
  Json.mkObj [
    ("kind",toJson "select-type-projection"),("sourceType",toJson srcType),
    ("status",toJson (if c.issue.isSome then "invalid" else "valid")),("sqlstate",toJson c.issue),
    ("schema",toJson "public"),("type",toJson p.target),("extension",toJson kind.extension),
    ("inputFunction",toJson (kind.input p.target)),("conditions",toJson conditions)]

end SQLean.SelectContract.TypeProjection
