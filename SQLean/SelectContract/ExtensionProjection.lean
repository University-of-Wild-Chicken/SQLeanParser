import SQLean.IndexContract.Lookup

/-! A typed slice of stock contrib signatures, for projections with no FROM.
A candidate fixes both the source types and the types seen by the selected
operator or function. It says nothing about the existence of an extension
in a fresh database. -/
namespace SQLean.SelectContract.ExtensionProjection
open Advanced
open Lean (Json toJson)

inductive Ty where
  | citext | cube | seg | ltree | trees | lquery | queries | ltxtquery | hstore
  | text | texts | int4 | float8 | bool | unknown
  deriving DecidableEq, BEq, Repr, Inhabited

def Ty.sql : Ty → String
  | .citext => "citext" | .cube => "cube" | .seg => "seg" | .ltree => "ltree"
  | .trees => "ltree[]" | .lquery => "lquery" | .queries => "lquery[]"
  | .ltxtquery => "ltxtquery" | .hstore => "hstore" | .text => "text"
  | .texts => "text[]" | .int4 => "int4" | .float8 => "float8"
  | .bool => "bool" | .unknown => "unknown"

def Ty.owner : Ty → Option String
  | .citext => some "citext"
  | .cube => some "cube"
  | .seg => some "seg"
  | .ltree | .trees | .lquery | .queries | .ltxtquery => some "ltree"
  | .hstore => some "hstore"
  | _ => none

private def unwrap (left right s : String) : Option String := do
  guard (s.startsWith left && s.endsWith right && left.length + right.length ≤ s.length)
  return ((s.drop left.length).dropEnd right.length).toString

private def digits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

/-- Exact millionths for the bounded decimal grammar. This also permits an
order check on segment endpoints without approximating the result of strtof. -/
private def coordinate (s : String) : Option Int := do
  let s := s.trimAscii.toString
  let negative := s.startsWith "-"
  let raw := if negative then (s.drop 1).toString else s
  let (whole,frac) ← match raw.splitOn "." with
    | [n] => some (n,"")
    | [n,f] => if digits f then some (if n.isEmpty then "0" else n,f) else none
    | _ => none
  guard (whole.length ≤ 6 && digits whole && frac.length ≤ 6)
  let significand := (← whole.toNat?) * 1000000 + frac.toNat?.getD 0 * 10^(6-frac.length)
  return if negative then -Int.ofNat significand else Int.ofNat significand

/-- Unlike cube input, a seg endpoint needs an integer part. -/
private def endpoint (s : String) : Option Int := do
  let raw := s.trimAscii.toString
  guard (!raw.startsWith "." && !raw.startsWith "-.")
  coordinate raw

private def segment (s : String) : Bool :=
  match s.splitOn ".." with
  | [n] => (endpoint n).isSome
  | [l,r] =>
    if l.trimAscii.isEmpty then (endpoint r).isSome
    else if r.trimAscii.isEmpty then (endpoint l).isSome
    else (endpoint l).any fun a => (endpoint r).any fun b => a ≤ b
  | _ => false

private def point (s : String) : Option Nat := do
  let numbers := s.splitOn ","
  guard (numbers.length ≤ 100 && numbers.all (fun n => (coordinate n).isSome))
  return numbers.length

private def boxOK (s : String) : Bool := Id.run do
  let raw := s.trimAscii.toString
  let bracketed := unwrap "[" "]" raw
  let input := (bracketed.getD raw).trimAscii.toString
  let some pair := unwrap "(" ")" input | return bracketed.isNone && (point input).isSome
  match pair.splitOn ")" with
  | [p] => return bracketed.isNone && (point p).isSome
  | [p,q] =>
    let q := q.trimAscii.toString
    if !q.startsWith "," then return false
    let rest := (q.drop 1).trimAscii.toString
    return rest.startsWith "(" &&
      (point p).any (fun n => point (rest.drop 1).toString == some n)
  | _ => return false

private def labelChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def pathOK (s : String) : Bool :=
  s.isEmpty || s.utf8ByteSize ≤ 512 && (s.splitOn ".").all fun level =>
    !level.isEmpty && level.toList.all labelChar

private def variant (s : String) : Bool :=
  let stem := s.toList.takeWhile labelChar
  !stem.isEmpty && (s.toList.drop stem.length).all (fun c => ['%','@','*'].contains c)

private def term (s : String) : String :=
  if s.startsWith "!" then (s.drop 1).toString else s

private def repeatOK (s : String) : Bool :=
  match s.splitOn "," with
  | [n] => digits n && n.length ≤ 4
  | [l,r] =>
    let bound := fun (n : String) => n.isEmpty || (digits n && n.length ≤ 4)
    bound l && bound r && l.toNat?.getD 0 ≤ r.toNat?.getD 65535
  | _ => false

private def levelOK (s : String) : Bool := Id.run do
  let parts := s.splitOn "{"
  let base := parts.headD ""
  if !parts.tail.isEmpty then
    let [endPart] := parts.tail | return false
    if !endPart.endsWith "}" || !repeatOK (endPart.dropEnd 1).toString then return false
  return base == "*" || ((term base).splitOn "|").all variant

private def queryOK (s : String) : Bool :=
  s.utf8ByteSize ≤ 512 && (s.splitOn ".").all levelOK

-- ltxtquery permits spaces between tokens, but not arbitrary ASCII
-- whitespace. Bound the entire input by the per-operand byte limit.
private def txtQueryOK (s : String) : Bool :=
  s.utf8ByteSize ≤ 255 && s.toList.all (fun c => c >= ' ') &&
  (s.splitOn "|").all fun disj =>
    (disj.splitOn "&").all fun atom => variant (term atom.trimAscii.toString)

private def arrayOK (p : String → Bool) (s : String) : Bool :=
  (unwrap "{" "}" s).any fun xs =>
    !xs.toList.contains '{' && !xs.toList.contains '}' && (xs.splitOn ",").all fun item =>
      let value := item.trimAscii.toString
      !value.isEmpty && value.toLower != "null" && p value

private def hstoreOK (s : String) : Bool :=
  let atom := fun (n : String) => !n.isEmpty && n.toList.all labelChar
  s.utf8ByteSize ≤ 4096 && (s.isEmpty || (s.splitOn ",").all fun pair =>
    match pair.splitOn "=>" with
    | [k,v] => atom k.trimAscii.toString &&
        (atom v.trimAscii.toString || v.trimAscii.toString == "\"NULL\"")
    | _ => false)

/-- This recognizer is intentionally incomplete. In particular a malformed
input never becomes a successful action with a vacuous type obligation. -/
def inputOK (ty : Ty) (s : String) : Bool :=
  !s.toList.contains '\u0000' && match ty with
    | .citext | .text => true
    | .cube => boxOK s
    | .seg => segment s
    | .ltree => pathOK s
    | .trees => arrayOK pathOK s
    | .lquery => queryOK s
    | .queries => arrayOK queryOK s
    | .ltxtquery => txtQueryOK s
    | .hstore => hstoreOK s
    | _ => false

inductive Input where
  | string (source : Ty) (raw : String)
  | number (value : Int)
  | keys (values : List String)
  deriving Repr, Inhabited

def Input.type : Input → Ty
  | .string ty _ => ty
  | .number _ => .int4
  | .keys _ => .texts

private def castType : TypeName → Option Ty
  | .named none "citext" => some .citext
  | .named none "cube" => some .cube
  | .named none "seg" => some .seg
  | .named none "ltree" => some .ltree
  | .named none "lquery" => some .lquery
  | .named none "ltxtquery" => some .ltxtquery
  | .named none "hstore" => some .hstore
  | .array (.named none "ltree") => some .trees
  | .array (.named none "lquery") => some .queries
  | .text => some .text
  | _ => none

private def input : Advanced.Expr → Option Input
  | .literal (.text s) => some (.string .unknown s)
  | .cast (.literal (.text s)) ⟨base,[]⟩ => do return .string (← castType base) s
  | .literal (.int n) => some (.number n)
  | .unary .neg (.literal (.int n)) => some (.number (-n))
  | .array xs => do
    guard (!xs.isEmpty)
    return .keys (← xs.mapM fun
      | .literal (.text s) => some s
      | _ => none)
  | _ => none

/-- Required conversions distinguish unknown literals from explicit casts.
Only the cube enlargement distance accepts implicit integer widening. -/
def Input.accepts (formal : Ty) : Input → Bool
  | .string ty s => (ty == .unknown || ty == formal || (ty == .citext && formal == .text)) && inputOK formal s
  | .number n => (formal == .int4 || formal == .float8) && n.natAbs ≤ 2147483647
  | .keys xs => formal == .texts && xs.all (inputOK .text)

structure Request where
  routine : Bool
  name : String
  sources : List Ty
  deriving Repr, Inhabited

structure Signature where
  arguments : List Ty
  result : Ty
  nullable : Bool := false
  deriving Repr, Inhabited, DecidableEq

private def compareName : BinOp → Option String
  | .eq => some "=" | .ne => some "<>" | .lt => some "<"
  | .le => some "<=" | .gt => some ">" | .ge => some ">="
  | _ => none

private def binaryName : BinOp → Option String
  | .sub => some "-"
  | op => compareName op

private def cmp (s : String) : Bool := ["=","<>","<","<=",">",">="].contains s

private def binaryBinding (op : String) (l r : Ty) : Option Signature := Id.run do
  let both := fun (x : Ty) => l == x && (r == x || r == .unknown)
  let result := fun (x y t : Ty) => some (Signature.mk [x,y] t false)
  if (cmp op || ["~<~","~<=~","~>~","~>=~"].contains op) &&
      ((l == .citext && r == .text) || (l == .text && r == .citext)) then return result .text .text .bool
  if cmp op && [Ty.citext,.cube,.seg,.ltree].contains l && both l then return result l l .bool
  if l == .citext && ["~<~","~<=~","~>~","~>=~","~","~*","!~","!~*","~~","~~*"].contains op then
    if both .citext then return result l l .bool
    if r == .text && ["~","~*","!~","!~*","~~","~~*"].contains op then return result l r .bool
  if ["@>","<@"].contains op then
    if [Ty.cube,.seg,.ltree,.hstore].contains l && both l then return result l l .bool
    if l == .trees && [Ty.ltree,.unknown].contains r then return result l .ltree .bool
  if both .seg && ["&&","&<","&>","<<",">>"].contains op then return result l l .bool
  if both .cube then
    if op == "&&" then return result l l .bool
    if ["<#>","<->","<=>"].contains op then return result l l .float8
  if l == .cube && r == .int4 && ["->","~>"].contains op then return result l r .float8
  if [Ty.trees,.ltree].contains l then
    if op == "~" && [Ty.unknown,.lquery].contains r then return result l .lquery .bool
    if op == "?" && [Ty.unknown,.queries].contains r then return result l .queries .bool
    if op == "@" && r == .ltxtquery then return result l r .bool
  if l == .ltree && op == "||" && r == .ltree then return result l r .ltree
  if l == .hstore then
    if op == "||" && both l then return result l l l
    if ["=","<>"].contains op && both l then return result l l .bool
    if op == "-" && [Ty.text,.texts,.hstore].contains r then return result l r l
    if op == "?" && [Ty.unknown,.text].contains r then return result l .text .bool
    if ["?|","?&"].contains op && r == .texts then return result l r .bool
    if op == "->" && [Ty.unknown,.text].contains r then return some ⟨[l,.text],.text,true⟩
    if op == "->" && r == .texts then return result l r .texts
  return none

/-- The citext extension adds overloads of several text functions. Unknown
arguments do not supply evidence for citext by themselves. With explicitly
mixed text/citext operands we defer if resolution could select a different
overload. -/
private def stringBinding (n : String) (xs : List Ty) : Option Signature := Id.run do
  if !xs.contains .citext then return none
  let ints := fun t => t == Ty.int4
  let str := fun t => [Ty.unknown,.citext,.text].contains t
  let pair := fun x y => [Ty.unknown,.citext].contains x && [Ty.unknown,.citext].contains y &&
    (x == .citext || y == .citext)
  let text := fun args => some (Signature.mk args .text false)
  match xs with
  | [_] =>
    if n == "bit_length" then return some ⟨[.text],.int4,false⟩
    if ["btrim","ltrim","rtrim","initcap"].contains n then return text [.text]
  | [x,y] =>
    if pair x y then
      if n == "strpos" then return some ⟨[.citext,.citext],.int4,false⟩
      if ["regexp_match","regexp_split_to_array"].contains n then
        return some ⟨[.citext,.citext],.texts,n == "regexp_match"⟩
    if str x && str y && ["btrim","ltrim","rtrim"].contains n then return text [.text,.text]
    if ints y && ["repeat","lpad","rpad","substr","substring"].contains n then return text [.text,.int4]
  | [x,y,z] =>
    if pair x y then
      if n == "split_part" && ints z then return text [.citext,.citext,.int4]
      if n == "replace" && [Ty.unknown,.citext].contains z then return text [.citext,.citext,.citext]
      if str z then
        if ["regexp_replace","translate"].contains n then return text [.citext,.citext,.text]
        if ["regexp_match","regexp_split_to_array"].contains n then
          return some ⟨[.citext,.citext,.text],.texts,n == "regexp_match"⟩
    if str x && ints y && str z && ["lpad","rpad"].contains n then return text [.text,.int4,.text]
    if ints y && ints z && ["substr","substring"].contains n then return text [.text,.int4,.int4]
  | [x,y,z,w] =>
    if pair x y && str z && str w && n == "regexp_replace" then return text [.citext,.citext,.text,.text]
  | _ => pure ()
  return none

private def routineBinding (n : String) (xs : List Ty) : Option Signature := Id.run do
  let direct := fun t => some (Signature.mk xs t false)
  match xs with
  | [.citext,.citext] =>
    if ["citext_cmp","citext_pattern_cmp"].contains n then return direct .int4
    if ["citext_pattern_le","citext_pattern_lt","citext_pattern_ge","citext_pattern_gt"].contains n then
      return direct .bool
    if ["citext_smaller","citext_larger"].contains n then return direct .citext
  | [.cube] =>
    if n == "cube_dim" then return direct .int4
    if n == "cube_size" then return direct .float8
    if n == "cube_is_point" then return direct .bool
  | [.cube,.cube] =>
    if ["cube_inter","cube_union"].contains n then return direct .cube
    if ["cube_distance","distance_taxicab","distance_chebyshev"].contains n then return direct .float8
  | [.cube,.int4] =>
    if ["cube_ll_coord","cube_ur_coord"].contains n then return direct .float8
  | [.cube,.int4,.int4] =>
    if n == "cube_enlarge" then return some ⟨[.cube,.float8,.int4],.cube,false⟩
  | [.hstore,.unknown] =>
    if n == "delete" then return some ⟨[.hstore,.text],.hstore,false⟩
  | [.hstore,.texts] =>
    if ["delete","slice"].contains n then return direct .hstore
  | [.hstore,.hstore] | [.hstore,.text] =>
    if n == "delete" then return direct .hstore
  | [.ltree] =>
    if n == "nlevel" then return direct .int4
  | _ => pure ()
  return none

def stock (req : Request) : Option Signature :=
  if req.routine then routineBinding req.name req.sources <|> stringBinding req.name req.sources
  else match req.sources with
    | [l,r] => binaryBinding req.name l r
    | _ => none

inductive Tail where
  | direct
  | isNull
  | compare (op : String) (rhs : Input)
  deriving Repr, Inhabited

structure Projection where
  extension : String
  routine : Bool
  symbol : String
  args : List Input
  tail : Tail
  label : Name
  deriving Repr, Inhabited

def Projection.request (p : Projection) : Request := ⟨p.routine,p.symbol,p.args.map Input.type⟩

private def form : Advanced.Expr → Option (Bool × String × List Advanced.Expr)
  | .binary op l r => do return (false,← binaryName op,[l,r])
  | .concat l r => some (false,"||",[l,r])
  | .containment l r reverse => some (false,if reverse then "<@" else "@>",[l,r])
  | .overlap l r => some (false,"&&",[l,r])
  | .regex l r insensitive neg =>
    some (false,(if neg then "!" else "") ++ (if insensitive then "~*" else "~"),[l,r])
  | .pattern l r insensitive => some (false,if insensitive then "~~*" else "~~",[l,r])
  | .jsonAccess .field l r => some (false,"->",[l,r])
  | .jsonExistence .key l r => some (false,"?",[l,r])
  | .jsonExistence .all l r => some (false,"?&",[l,r])
  | .jsonExistence .any l r => some (false,"?|",[l,r])
  | .pgScalar (.operatorCall ⟨[],op,false⟩ false) [l,r] => some (false,op,[l,r])
  | .call [n] xs => some (true,n,xs)
  | .call ["pg_catalog","btrim"] xs => some (true,"btrim",xs)
  | _ => none

private def splitExpr : Advanced.Expr → Option (Advanced.Expr × Tail)
  | .binary op (lhs@(.call ..)) rhs => do return (lhs,.compare (← compareName op) (← input rhs))
  | .isNull arg _ => some (arg,.isNull)
  | expr => some (expr,.direct)

def project : Advanced.Query → Option Projection
  | ⟨.select ⟨[.expression expr alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ => do
    guard (alias.all TableNamespace.idOK)
    let (app,tail) ← splitExpr expr
    let (routine,symbol,args) ← form app
    let inputs ← args.mapM input
    let ext ← inputs.findSome? (fun x => x.type.owner)
    guard (inputs.all (fun x => x.type.owner.all (· == ext)))
    let natural := match tail with
      | .direct => if routine then symbol else "?column?"
      | _ => "?column?"
    return ⟨ext,routine,symbol,inputs,tail,alias.getD natural⟩
  | _ => none

def Projection.output (p : Projection) (s : Signature) : Ty × Bool :=
  match p.tail with
  | .direct => (s.result,s.nullable)
  | .isNull => (.bool,false)
  | .compare .. => (.bool,s.nullable)

/-- Shape and input validation do not consult the user's extension inventory. -/
def Projection.compatible (p : Projection) (s : Signature) : Bool :=
  s.arguments.length == p.args.length && (s.arguments.zip p.args).all (fun (t,x) => x.accepts t) &&
    match p.tail with
    | .compare op rhs =>
      cmp op && [Ty.citext,.text,.int4,.texts].contains s.result && rhs.accepts s.result &&
        (rhs.type == s.result || rhs.type == .unknown)
    | _ => true

/-- Resolution returns the selected signature, including the formal types
after coercion. A hidden type, ambiguity or a set-returning overload does
not give the required binding. -/
structure Catalog where
  visible : String → Bool
  resolve : Request → Option Signature
  comparison : String → Ty → Ty → Option Signature

def stockCatalog : Catalog :=
  ⟨fun _ => true,stock,fun op t actual =>
    if cmp op && [Ty.citext,.text,.int4,.texts].contains t && (actual == t || actual == .unknown) then
      some ⟨[t,t],.bool,false⟩ else none⟩

def Tail.bound (env : Catalog) (t : Ty) : Tail → Prop
  | .compare op rhs => env.comparison op t rhs.type = some ⟨[t,t],.bool,false⟩
  | _ => True

structure Binding (env : Catalog) (p : Projection) (s : Signature) : Prop where
  visible : env.visible p.extension = true
  application : env.resolve p.request = some s
  comparison : p.tail.bound env s.result

structure Column where
  label : Name
  type : Ty
  nullable : Bool
  deriving DecidableEq, Repr

def Projection.column (p : Projection) (s : Signature) : Column :=
  ⟨p.label,(p.output s).1,(p.output s).2⟩

inductive Analyzed (env : Catalog) (q : Advanced.Query) : Column → Prop where
  | application (shape : project q = some p) (lookup : Binding env p s)
      (inputs : p.compatible s = true) : Analyzed env q (p.column s)

theorem Analyzed.unique (one : Analyzed env q a) (two : Analyzed env q b) : a = b := by
  cases one with
  | application shape lookup _ =>
    cases two with
    | application shape' lookup' _ =>
      cases Option.some.inj (shape.symm.trans shape')
      cases Option.some.inj (lookup.application.symm.trans lookup'.application)
      rfl

structure Plan (q : Advanced.Query) where
  projection : Projection
  signature : Signature
  shape : project q = some projection
  selected : stock projection.request = some signature
  checked : projection.compatible signature = true

theorem Plan.standard (p : Plan q) : Binding stockCatalog p.projection p.signature := by
  refine ⟨rfl,p.selected,?_⟩
  have checked := p.checked
  unfold Projection.compatible at checked
  cases e : p.projection.tail with
  | direct | isNull => trivial
  | compare op rhs =>
    rw [e] at checked
    simp only [Bool.and_eq_true] at checked
    have ok := checked.2
    exact ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨⟨ok.1.1.1,ok.1.1.2⟩,ok.2⟩)

theorem Plan.transfer (p : Plan q) (matchesStock : Binding env p.projection p.signature) :
    Analyzed env q col ↔ col = p.projection.column p.signature := by
  have witness := Analyzed.application p.shape matchesStock p.checked
  exact ⟨fun other => other.unique witness, fun e => e.symm ▸ witness⟩

/-- The stock witness is constructed before any environmental assumptions. -/
theorem Plan.inhabited (p : Plan q) :
    Analyzed stockCatalog q (p.projection.column p.signature) :=
  (p.transfer p.standard).mpr rfl

inductive Converted : List Ty → List Input → Prop where
  | nil : Converted [] []
  | cons (head : Input.accepts t x = true) (rest : Converted ts xs) :
      Converted (t :: ts) (x :: xs)

/-- Every positional input passes the appropriate conversion, including
unknown right operands. Equality of lengths rules out silently truncating a
malformed argument vector with zip. -/
private theorem positional {ts : List Ty} {xs : List Input}
    (count : ts.length = xs.length)
    (accepted : (ts.zip xs).all (fun (t,x) => x.accepts t) = true) :
    Converted ts xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> first | exact .nil | contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at count
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at accepted
      exact .cons accepted.1 (ih count accepted.2)

theorem Plan.arguments (p : Plan q) :
    Converted p.signature.arguments p.projection.args := by
  have accepted := p.checked
  simp only [Projection.compatible,Bool.and_eq_true,beq_iff_eq] at accepted
  exact positional accepted.1.1 accepted.1.2

theorem Plan.missing (p : Plan q) (absent : env.visible p.projection.extension = false) :
    ¬ Analyzed env q col := by
  intro h
  cases h with
  | application shape lookup _ =>
    cases Option.some.inj (p.shape.symm.trans shape)
    exact Bool.false_ne_true (absent.symm.trans lookup.visible)

structure Certificate (src : String) (q : Advanced.Query) where
  isolated : IndexContract.Lookup.compact src = true
  empty : Advanced.decodeCatalogJson src = .ok []
  plan : Plan q

def check? (src : String) (q : Advanced.Query) : Option (Certificate src q) := do
  match shape : project q with
  | some p =>
    match selected : stock p.request with
    | some s =>
      if checked : p.compatible s then
        if isolated : IndexContract.Lookup.compact src then
          match empty : Advanced.decodeCatalogJson src with
          | .ok [] => return ⟨isolated,empty,⟨p,s,shape,selected,checked⟩⟩
          | _ => none
      none
    | none => none
  | none => none

def conditions := [
  "The named PostgreSQL 16.15 extension is installed in public with stock types, input functions and scalar signatures. UTF8, pg_catalog followed by public, and the default database collation.",
  "The displayed overloads, implicit conversions and comparisons resolve as shown, without competing objects, shadowing, parser hooks or concurrent DDL.",
  "This certifies analysis and the result descriptor. Execution, permissions, regex evaluation and value-dependent runtime errors remain external."]

def profileName := "sqlean-pg16-extension-projection-v0.1"

def Certificate.columnJson (c : Certificate src q) : Json :=
  let col := c.plan.projection.column c.plan.signature
  let spelling := match col.type with
    | .int4 => "int32"
    | .float8 => "double precision"
    | t => t.sql
  Json.mkObj [("name",toJson col.label),("type",toJson spelling),("nullable",toJson col.nullable)]

def Certificate.collation (c : Certificate src q) : Option String :=
  let col := c.plan.projection.column c.plan.signature
  if [Ty.text,.texts,.citext].contains col.type then some "default" else none

def Certificate.json (c : Certificate src q) : Json :=
  let p := c.plan.projection
  let s := c.plan.signature
  let outer := match p.tail with
    | .direct => Json.null
    | .isNull => Json.mkObj [("kind",toJson "null-test")]
    | .compare op rhs => Json.mkObj [("kind",toJson "comparison"),("name",toJson op),
        ("rightType",toJson rhs.type.sql),("operandType",toJson s.result.sql)]
  Json.mkObj [("kind",toJson "select-extension-projection"),("status",toJson "valid"),
    ("extension",toJson p.extension),("application",toJson (if p.routine then "routine" else "operator")),
    ("name",toJson p.symbol),("sourceTypes",toJson (p.request.sources.map Ty.sql)),
    ("argumentTypes",toJson (s.arguments.map Ty.sql)),("resultType",toJson s.result.sql),
    ("outer",outer),("conditions",toJson conditions)]

end SQLean.SelectContract.ExtensionProjection
