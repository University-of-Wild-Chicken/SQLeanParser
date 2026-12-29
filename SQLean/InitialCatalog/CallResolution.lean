import SQLean.InitialCatalog.Functions
import SQLean.InitialCatalog.ScalarOperators
import SQLean.InitialCatalog.Settings

/-! First errors in stock PostgreSQL 16.15 applications.

For a single positional candidate the existing FunctionInventory checks
every competing pg_proc row at that arity, including default arguments
and type-name casts. Transform explicit arguments in order, filter by all
known OIDs, and only then convert unknown constants in argument order.
No negative conclusion follows merely from an incomplete input judgment.
Special overload families below are checked separately against pg_proc. -/
namespace SQLean.InitialCatalog.CallResolution
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-call-resolution-v0.1"

def conditions := [
  "PostgreSQL 16.15 on 64-bit Linux in UTF8 and the C locale, with XML support and the bootstrap role sqlean_test.",
  "The stock pg_proc, pg_cast and pg_type identities are visible. Only parse analysis is covered. Function results and runtime effects remain external."]

inductive Phase where
  | argument | selection | conversion | descriptor
  deriving BEq, Repr

def Phase.detail : Phase → String
  | .argument => "An argument or explicitly cast literal failed analysis before call lookup"
  | .selection => "The stock signatures do not yield one applicable overload"
  | .conversion => "The selected signature cannot convert a supplied argument"
  | .descriptor => "The source columns or projected target do not match the requested descriptor"

structure FailureInfo where
  phase : Phase
  state : String

private inductive Stop where
  | outside
  | error (info : FailureInfo)

private abbrev Result := Except Stop

private def need (ok : Bool) : Result Unit := unless ok do throw .outside
private def reject (p : Phase) (state : String) : Result α := throw (.error ⟨p,state⟩)
private def missing : Result α := reject .selection "42883"
private def ambiguous : Result α := reject .selection "42725"

private def digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit
private def letters (s : String) := !s.isEmpty && s.toList.all Char.isAlpha
private def hex (s : String) :=
  !s.isEmpty && s.toLower.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- oidin, xidin and xid8in read a base-zero integer. A short all-digit
octal prefix cannot overflow before the first invalid digit. The vector
input routines use a different convention for the end pointer. -/
private def badOctal (s : String) :=
  s.length ≤ 10 && s.startsWith "0" && digits s && (s.contains '8' || s.contains '9')

private def badVector (s : String) : Bool := Id.run do
  let (n,rest) := s.toList.span Char.isDigit
  unless !n.isEmpty && n.length ≤ 3 && n.head? != some '0' && rest.length ≤ 32 do return false
  return letters (String.ofList rest) ||
    (rest.head? == some ',' && digits (String.ofList rest.tail))

private def unknownType (s : String) :=
  s.utf8ByteSize ≤ 63 && s.toList.head?.any (fun c => 'a' ≤ c && c ≤ 'z') &&
    s.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c == '_' || c.isDigit) &&
    (PostgresGrammar.Generated.keyword s).isNone && !catalogNames.contains s

private def lsn (s : String) : Bool :=
  match s.splitOn "/" with
  | [a,b] => a.length ≤ 8 && b.length ≤ 8 && hex a && hex b
  | _ => false

/-- A short phrase with simple unquoted lexemes. No implicit operator,
backslash quoting or weight annotation can change its token boundaries. -/
private def phrase (s : String) : Result Unit := do
  let [a,op,b] := s.splitOn " " | throw .outside
  need (a.length ≤ 32 && b.length ≤ 32 && letters a)
  if op == "<->" && b.startsWith "(" && letters (b.drop 1).toString then
    return ← reject .argument "42601"
  let n := ((op.drop 1).dropEnd 1).toString
  need (op.startsWith "<" && op.endsWith ">" && letters b && digits n && n.length ≤ 6)
  if n.toNat?.any (· > 16384) then return ← reject .argument "22023"
  throw .outside

/-- float8in checks strtod's range error before inspecting any junk
after the exponent. A nonzero integral significand times 10^309 already
exceeds the greatest finite double regardless of rounding. -/
private def hugeExponent (s : String) : Bool := Id.run do
  let [a,rest] := s.toLower.splitOn "e" | return false
  let (b,tail) := rest.toList.span Char.isDigit
  return digits a && a.length ≤ 9 && a.toNat?.any (· > 0) && b.length == 3 &&
    (String.ofList b).toNat?.any (· ≥ 309) && tail.all Char.isAlphanum

private def checkLiteral (t : ScalarType) (s : String) : Result Unit := do
  need (s.utf8ByteSize ≤ 1024)
  match t with
  | .catalogAtom .oid | .catalogAtom .xid | .catalogAtom .xid8 =>
    if badOctal s then return ← reject .conversion "22P02"
    need (digits s && s.length ≤ 9)
    return ()
  | .catalogAtom .pgLsn =>
    -- pg_lsn_in requires the separator even when the input contains
    -- punctuation outside the domain of the two hexadecimal fields.
    unless s.contains '/' do reject .conversion "22P02"
    need (s.toList.all fun c => c.isAlphanum || c == '/')
    unless lsn s do reject .conversion "22P02"
    return ()
  | .real | .doublePrecision =>
    if hugeExponent s then return ← reject .conversion "22003"
    need (s.isEmpty || digits s || letters s)
  | .catalogAtom .xml =>
    -- A bare opening tag without the closing element fails XML content input.
    if s.startsWith "<" && s.endsWith ">" && letters ((s.drop 1).dropEnd 1).toString then
      return ← reject .conversion "2200N"
    throw .outside
  | _ => pure ()
  match LiteralInput.classify t s with
  | .accepted => pure ()
  | .refused state => reject .conversion state
  | _ => throw .outside

private inductive Argument where
  | known (type : ScalarType)
  | unknown (literal : Option String)
  deriving BEq

private def argument (e : Advanced.Expr) : Result Argument := do
  match e with
  | .literal (.text s) => return .unknown (some s)
  | .null => return .unknown none
  | .column none n none =>
    need (TableNamespace.idOK n)
    return ← reject .argument "42703"
  | .cast (.literal (.text s)) ⟨.named ns name,[]⟩ =>
    need (ns.all (· == "pg_catalog"))
    if ["xid","xid8","oid"].contains name && badOctal s then return ← reject .argument "22P02"
    if name == "regtype" && unknownType s then return ← reject .argument "42704"
  | .cast (.literal _) _ | .cast .null _ | .literal _ | .decimal _ => pure ()
  | .array fields => need (!fields.isEmpty && fields.all fun a => a matches .literal _)
  | .call path [.literal (.int a),.literal (.int b)] =>
    need ((builtinName path).any (fun n => ["int4range","int8range","numrange"].contains n) &&
      a ≤ 2147483647 && b ≤ 2147483647)
  | _ => throw .outside
  let .ok typed := checkCompleteExpr 256 .basicV37 [] .empty e | throw .outside
  need (typed.uses.isEmpty && (typed.derivation == .none || typed.derivation == .implicit .databaseDefault))
  let some t := typed.type | throw .outside
  return .known t.base.unmodified

/-- The implicit pg_cast graph restricted to this domain is checked in the
native gate. Use the ordinary scalar rules plus the integral OID edges.
Never interpret an unsupported source or target as a missing conversion. -/
private def scalarDomain : ScalarType → Bool
  | .smallInt | .int32 | .int64 | .real | .doublePrecision | .numeric []
  | .bool | .text | .varchar [] | .char [] | .json | .jsonb
  | .catalogAtom .oid | .catalogAtom .xid | .catalogAtom .xid8
  | .catalogAtom .pgLsn | .catalogAtom .xml => true
  | _ => false

private def implicitEdge (source target : ScalarType) : Bool :=
  implicitCast source target || (target == .catalogAtom .oid &&
    [ScalarType.smallInt,.int32,.int64].contains source)

private def covered (types : List ScalarType) (args : List Argument) : Bool :=
  args.length == types.length && types.all scalarDomain && args.all fun
    | .known t => scalarDomain t
    | .unknown _ => true

private def compatible : Argument × ScalarType → Bool
  | (.known x,t) => implicitEdge x t
  | (.unknown _,_) => true

private def convert (pairs : List (Argument × ScalarType)) : Result Unit := do
  for (a,t) in pairs do
    if let .unknown (some s) := a then checkLiteral t s

private def fit (types : List ScalarType) (args : List Argument) : Result Unit :=
  if covered types args then
    let pairs := args.zip types
    if pairs.all compatible then convert pairs else missing
  else throw .outside

/-- Any known incompatible argument refutes the only positional candidate,
even if an earlier untyped literal would fail the candidate's input routine. -/
private theorem mismatch_precedes_input {types : List ScalarType} {args : List Argument}
    {x t : ScalarType} (domain : covered types args = true)
    (slot : (Argument.known x,t) ∈ args.zip types) (mismatch : implicitEdge x t = false) :
    fit types args = Except.error (.error ⟨.selection,"42883"⟩) := by
  have failed : (args.zip types).all compatible = false := by
    cases h : (args.zip types).all compatible with
    | false => rfl
    | true =>
      have possible := List.all_eq_true.mp h _ slot
      simp [compatible, mismatch] at possible
  simp only [fit,domain,failed,ite_true,Bool.false_eq_true,ite_false]
  rfl

/-- A successful fit checks every known OID and every unknown literal in
the given argument order. The arity guard precludes truncation by zip. -/
private theorem fit_success {types : List ScalarType} {args : List Argument}
    (h : fit types args = .ok ()) :
    args.length = types.length ∧
    (∀ slot ∈ args.zip types, compatible slot = true) ∧ convert (args.zip types) = .ok () := by
  unfold fit at h
  split at h
  next domain =>
    have arity := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp domain).1).1
    simp only [beq_iff_eq] at arity
    dsimp only at h
    split at h
    next possible => exact ⟨arity,List.all_eq_true.mp possible,h⟩
    next => cases h
  next => cases h

private def matchesArity (n : Nat) (p : FunctionInventory.Signature) : Bool :=
  !p.variadicText && n ≤ p.inputs.length && p.inputs.length ≤ n + p.defaults

private def candidate (name : Name) (args : List Argument) : Result FunctionInventory.Signature := do
  let [p] := FunctionInventory.signatures.filter (fun p => p.name == name && matchesArity args.length p)
    | throw .outside
  let some types := (p.inputs.take args.length).mapM FunctionInventory.scalar | throw .outside
  fit types args
  return p

private def textSlot : Argument → Bool
  | .unknown _ => true
  | .known t => t.isString

/-- date_trunc and to_char retain candidates from incompatible argument
categories for an unknown operand. At (date,unknown), the exact date
match leaves time and timetz tied. SMALLINT has no exact or preferred
match among the int4, int8 and numeric series signatures. -/
private def overloads (name : Name) (args : List Argument) : Result Unit := do
  match name,args with
  | "date_trunc",[a,.unknown _] | "to_char",[.unknown _,a] =>
    need (textSlot a)
    ambiguous
  | "timestamptz",[.known .date,.unknown _]
  | "generate_series",[.known .smallInt,.known .smallInt]
  | "generate_series",[.known .smallInt,.known .smallInt,.known .smallInt] => ambiguous
  | "to_json",[.unknown _] | "to_jsonb",[.unknown _] =>
    reject .selection "42804"
  | "range_minus",[.known a,.known b] =>
    need (a.singleRange?.isSome && b.singleRange?.isSome && a != b)
    missing
  | "array_sample",[.known (.array _),.known t] =>
    need (scalarDomain t && !implicitEdge t .int32)
    missing
  | "pg_lsn",[.known .bool] => missing
  | "pg_current_wal_lsn",_ :: _ | "pg_current_wal_flush_lsn",_ :: _
  | "pg_current_wal_insert_lsn",_ :: _ | "pg_last_wal_receive_lsn",_ :: _
  | "pg_last_wal_replay_lsn",_ :: _ | "pg_is_in_recovery",_ :: _ => missing
  | "xpath",[_,_] => fit [.text,.catalogAtom .xml] args
  | "tsquery",[.unknown (some s)] => phrase s
  | _,_ => discard (candidate name args)

private def application (e : Advanced.Expr) : Result Unit := do
  match e with
  | .call path args =>
    let some name := builtinName path | throw .outside
    need (args.length ≤ 100)
    overloads name (← args.mapM argument)
  | .namedCall path args =>
    let some name := builtinName path | throw .outside
    need (args.length ≤ 100)
    discard (args.mapM fun a => argument a.expression)
    -- A right-hand expression transforms before named slots are matched.
    let [.named n _ _] := args | throw .outside
    need (name == "parse_ident" && TableNamespace.idOK n && n != "str")
    missing
  | _ => throw .outside

/-- Range functions transform before the select list, and before the
outer AS (...) record definition. OUT names and ordinality are visible
only if the call itself passed argument analysis. -/
private def source (s : Advanced.Select) (src : Advanced.From) : Result Unit := do
  match src with
  | .rangeFunction (.call path args) alias aliases _ ord =>
    let some name := builtinName path | throw .outside
    need (args.length ≤ 100)
    let xs ← args.mapM argument
    overloads name xs
    let p ← candidate name xs
    need (!p.outputs.isEmpty && !p.returnsSet && alias.all TableNamespace.idOK &&
      aliases.all TableNamespace.idOK)
    let fields := (p.outputs.map Prod.fst) ++ (if ord then ["ordinality"] else [])
    if aliases.length > fields.length then return ← reject .descriptor "42P10"
    let labels := aliases ++ fields.drop aliases.length
    let [.expression (.column none n none) _] := s.items | throw .outside
    need (TableNamespace.idOK n && n != alias.getD name && !labels.contains n)
    reject .descriptor "42703"
  | .rangeFunction e .. => application e
  | .functionTable spec [e] =>
    need (!spec.rowsFrom && !spec.ordinality && spec.descriptors == [[]] &&
      !spec.outerDescriptor.isEmpty)
    application e
  | _ => throw .outside

private def column (label : Name) (t : ScalarType) (nullable := true) : OutputColumn :=
  ⟨label,⟨t,nullable⟩,t.defaultCollation⟩

/-- tidin reads through the closing parenthesis. Empty offset is zero
because its unsigned conversion need not consume a decimal digit. -/
private def tid (raw : String) : Bool := Id.run do
  let [s,rest] := raw.splitOn ")" | return false
  let [x,y] := (s.drop 1).toString.splitOn "," | return false
  return s.startsWith "(" && x.length ≤ 9 && digits x && y.length ≤ 4 &&
    (y.isEmpty || digits y) && (rest.isEmpty || letters rest)

private def pair (s : String) : Bool :=
  match s.splitOn "," with
  | [x,y] => digits x && digits y && x.length ≤ 8 && y.length ≤ 8
  | _ => false

private def contextualCast (e : Advanced.Expr) : Result OutputColumn := do
  let .cast (.literal (.text raw)) ⟨.named ns name,mods⟩ := e | throw .outside
  need (ns.all (· == "pg_catalog") && raw.utf8ByteSize ≤ 1024)
  if let [m] := mods then
    need (m ≤ 2147483647 && ["regtype","money","inet","pg_lsn","oid","xid","xid8",
      "int2vector","oidvector","tid","macaddr","macaddr8"].contains name)
    return ← reject .argument "42601"
  need mods.isEmpty
  if name == "regtype" && unknownType raw then return ← reject .argument "42704"
  if ["oid","xid","xid8"].contains name && badOctal raw then return ← reject .argument "22P02"
  if ["oidvector","int2vector"].contains name && badVector raw then return ← reject .argument "22P02"
  if digits raw && raw.length ≤ 9 then
    if name == "oid" then return column name (.catalogAtom .oid) false
    if name == "xid" then return column name (.catalogAtom .xid) false
    if name == "xid8" then return column name (.catalogAtom .xid8) false
  if name == "polygon" && (pair raw || (raw.startsWith "(" && raw.endsWith ")" &&
      pair ((raw.drop 1).dropEnd 1).toString)) then return column name (.catalogAtom .polygon) false
  if name == "tid" && tid raw then return column name (.catalogAtom .tid) false
  if name == "inet" then
    let groups := raw.splitOn ":"
    if groups.length == 8 && groups.all (fun g => g.length ≤ 4 && hex g) then
      return column name (.catalogAtom .inet) false
  need (["inet","macaddr","macaddr8"].contains name)
  -- Reuse the independently guarded single-target input descriptor
  -- when the cast is nested under a larger target list, operator or ORDER BY.
  match ScalarOperators.evaluate {body := .select {items := [.expression e none]}} with
  | some (.ok [c]) => return c
  | some (.error state) => reject .argument state
  | _ => throw .outside

private def coordinate (e : Advanced.Expr) : Result Unit := do
  match e with
  | .literal (.int n) => need (n ≤ 2147483647)
  | .column none n none =>
    need (TableNamespace.idOK n)
    reject .argument "42703"
  | _ => throw .outside

private def point (e : Advanced.Expr) : Result Unit := do
  let .call p [x,y] := e | throw .outside
  need (builtinName p == some "point")
  coordinate x
  coordinate y

private def geometry (a b : Advanced.Expr) : Result Unit := do
  point a
  let .call p [.call c [center,radius]] := b | throw .outside
  need (builtinName p == some "polygon" && builtinName c == some "circle")
  point center
  coordinate radius

private def knownRole : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.named ns "regrole",[]⟩ =>
    ns.all (· == "pg_catalog") && roleNames.contains s
  | _ => false

private def expression (e : Advanced.Expr) : Result OutputColumn := do
  match e with
  | .cast .. => contextualCast e
  | .call p [.literal (.text raw)] =>
    if builtinName p == some "polygon" then
      need (pair raw)
      return column "polygon" (.catalogAtom .polygon) false
    application e
    throw .outside
  | .call p [a,b,.literal (.text _),.literal (.bool _)] =>
    if builtinName p == some "makeaclitem" && knownRole a && knownRole b then
      return column "makeaclitem" (.catalogAtom .aclitem)
    application e
    throw .outside
  | .call .. | .namedCall .. =>
    application e
    throw .outside
  | .containment l r true =>
    geometry l r
    return column "?column?" .bool
  | .pgScalar (.operatorCall _ false) [l,r] =>
    geometry l r
    throw .outside
  | .aggregate .sum a _ =>
    let .unknown _ ← argument a | throw .outside
    ambiguous
  | .binary .mul (.cast (.literal (.text x)) ⟨.named ns "money",[]⟩) (.literal (.text y)) =>
    -- The preferred numeric right operand for money * unknown is float8.
    need (ns.all (· == "pg_catalog") && digits x && x.length ≤ 9 &&
      y.utf8ByteSize ≤ 1024 && hugeExponent y)
    reject .conversion "22003"
  | .binary .mod a b =>
    let .known t ← argument a | throw .outside
    let .unknown _ ← argument b | throw .outside
    need (t == .doublePrecision || t == .real)
    missing
  | .binary .add a b =>
    let c ← contextualCast a
    let .known t ← argument b | throw .outside
    need (c.type.base == .catalogAtom .inet && (t == .real || t == .doublePrecision))
    missing
  | _ => throw .outside

private def analyze (q : Advanced.Query) : Result (List OutputColumn) := do
  let ⟨.select s,[],false,order,none,none,[],false⟩ := q | throw .outside
  need (!s.distinct && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone)
  if let some src := s.source then
    match src with
    | .derived ⟨.values [[.literal (.int n)]],[],false,[],none,none,[],false⟩ alias cols false =>
      -- A known nonempty scope only allows closed target casts.
      need (n ≤ 2147483647 && TableNamespace.idOK alias && cols.length ≤ 1 &&
        cols.all TableNamespace.idOK && s.items.all fun it => it matches .expression (.cast ..) _)
    | _ =>
      source s src
      throw .outside
  need (!s.items.isEmpty && s.items.length ≤ 1664)
  let out ← s.items.mapM fun it => do
    let .expression e alias := it | throw .outside
    need (alias.all TableNamespace.idOK)
    let c ← expression e
    return {c with name := alias.getD c.name}
  need (s.whereClause.all fun e => e matches .literal (.bool _))
  match order with
  | [] => pure ()
  | [⟨.literal (.int n),.basic _,_⟩] =>
    need (n ≤ 2147483647)
    if n == 0 || n > out.length then return ← reject .descriptor "42P10"
    need ((out[n - 1]?).any (·.type.base == .catalogAtom .inet))
  | _ => throw .outside
  return out

def evaluate (q : Advanced.Query) : Option (Except FailureInfo (List OutputColumn)) :=
  match analyze q with
  | .ok cols => some (.ok cols)
  | .error (.error info) => some (.error info)
  | .error .outside => none

structure Certificate (q : Advanced.Query) where
  result : Except FailureInfo (List OutputColumn)
  derived : evaluate q = some result

def check? (q : Advanced.Query) : Option (Certificate q) :=
  match h : evaluate q with
  | some result => some ⟨result,h⟩
  | none => none

end SQLean.InitialCatalog.CallResolution
