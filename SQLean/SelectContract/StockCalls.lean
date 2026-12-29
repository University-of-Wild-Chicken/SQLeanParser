import SQLean.SelectContract.Spec
import SQLean.TextSearchContract.Spec

/-! Closed inputs for selected PostgreSQL 16 positional calls.
A projection uses typed arguments. A missing routine or text search
object instead needs independent evidence about its namespace. -/
namespace SQLean.SelectContract.StockCalls
open Advanced

/-- Known operands have the same unmodified type. An unknown non-null
string may stand for text only. A bare NULL takes the array element type. -/
def fits (element : ScalarType) (e : Advanced.Expr) (input : ScalarInput) : Bool :=
  match e,input with
  | .null,.unknown true => true
  | .literal (.text _),.unknown false => element == .text
  | _,.known t => t.base.unmodified == element
  | _,_ => false

/-- Exact instantiations of the anycompatiblearray declarations.
One concrete array fixes the common element type. Do not infer a wider
common type or accept a literal that needs an unverified input function. -/
def arrayResult (name : Name) (a : ExactType) (tail : List (Advanced.Expr × ScalarInput)) :
    Option ScalarType := do
  let .array t := a.base.unmodified | none
  guard ([ScalarType.bool,.int32,.int64,.smallInt,.text].contains t)
  let same := fun (p : Advanced.Expr × ScalarInput) => fits t p.1 p.2
  match name,tail with
  | "array_cat", [(_, .known b)] => guard (b.base.unmodified == .array t); return .array t
  | "array_replace", [x,y] => guard (same x && same y); return .array t
  | "array_append", [x] | "array_remove", [x] => guard (same x); return .array t
  | "array_position", [x] => guard (same x); return .int32
  | "array_positions", [x] => guard (same x); return .array .int32
  | _,_ => none

def result (name : Name) (args : List Advanced.Expr) (types : List ExprType) : Option ScalarType := do
  match name,args.zip (scalarInputs args types) with
  | "to_json",[(_, .known t)] | "to_jsonb",[(_, .known t)] =>
    guard ([ScalarType.bool,.int32,.int64,.smallInt,.text,.date,.timestamp [],.timestampTZ []].contains
      t.base.unmodified)
    return if name == "to_json" then .json else .jsonb
  | "array_prepend",[x,(_, .known a)] => arrayResult "array_append" a [x]
  | _,(_, .known a)::tail => arrayResult name a tail
  | _,_ => none

structure Arguments (name : Name) (args : List Advanced.Expr) (out : ScalarType) : Prop where
  derived : ∃ types effects,
    ExprListValidCore NoSubqueries [] [] .empty args types [] ∧
    ExprCollationListValidCore NoSubqueries .basicV37 [] [] .empty args types effects ∧
    effects.all (fun c => c == .none || c == .implicit .databaseDefault) = true ∧
    result name args types = some out

def field (label : Name) (t : ScalarType) : OutputColumn :=
  ⟨label,⟨t,true⟩,t.defaultCollation⟩

inductive Projects : Advanced.Query → Name → OutputColumn → Prop where
  | scalar (stock : builtinName path = some n) (inputs : Arguments n args t) :
      Projects ⟨.select ⟨[.expression (.call path args) alias],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ n (field (alias.getD n) t)
  | range (stock : builtinName path = some n) (inputs : Arguments n args t)
      (one : labels.length ≤ 1) :
      Projects ⟨.select ⟨[.all none none],some (.rangeFunction (.call path args) alias labels lat false),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ n
        (field (labels.head?.getD (alias.getD n)) t)

/-- SQL attribute notation requires a single operand exposing a field.
Bare literals cannot supply one. -/
def atom : Advanced.Expr → Bool
  | .literal _ | .null | .decimal _ | .unary .neg (.literal (.int _))
  | .unary .pos (.literal (.int _)) => true
  | _ => false

def written : Advanced.Expr → Option (Name × List Advanced.Expr)
  | .call [n] args => some (n,args)
  | .namedCall [n] args => some (n,args.map CallArgument.expression)
  | _ => none

/-- A function table's flat expression list can contain typmod
expressions after the calls. Only its first slot always denotes a call. -/
inductive RequiredRange (e : Advanced.Expr) : Advanced.From → Prop where
  | call : RequiredRange e (.rangeFunction e a cs lat ord)
  | first : RequiredRange e (.functionTable spec (e :: tail))
  | left (child : RequiredRange e l) : RequiredRange e (.join kind l r predicate)
  | right (child : RequiredRange e r) : RequiredRange e (.join kind l r predicate)

inductive Binding (routines types : List Name) (n : Name) (args : List Advanced.Expr) : Prop where
  | routine (entry : n ∈ routines)
  | conversion (arity : args.length = 1) (entry : n ∈ types)
  | projection (arity : args.length = 1) (complex : args.all atom ≠ true)

def RangeBound (routines types : List Name) (q : Advanced.Query) : Prop :=
  ∀ s f e n args, q.body = .select s → s.source = some f →
    RequiredRange e f → written e = some (n,args) → Binding routines types n args

theorem unbound (absent : n ∉ routines) (noType : n ∉ types) (literal : args.length ≠ 1 ∨ args.all atom = true) :
    ¬ Binding routines types n args := by
  intro bound
  cases bound with
  | routine e => exact absent e
  | conversion _ e => exact noType e
  | projection one c => exact c (literal.resolve_left (fun h => h one))

/-- Named arguments must form a suffix, and each formal name may be
supplied once. This precedes any need for an overload inventory. -/
def Ordered (args : List CallArgument) : Prop :=
  (args.filterMap CallArgument.name?).Nodup ∧
    (args.dropWhile (·.name?.isNone)).all (·.name?.isSome) = true

instance (args) : Decidable (Ordered args) := by unfold Ordered; infer_instance

def RangeNotation (q : Advanced.Query) : Prop :=
  ∀ s f path args, q.body = .select s → s.source = some f →
    RequiredRange (.namedCall path args) f → Ordered args

def suppliedNames (s : TextSearchContract.State) (dictionary : Bool) : List Name :=
  let ids := if dictionary then s.dictionaries.map (·.id) else s.configurations.map (·.id)
  (ids.filter fun id => s.searchPath.contains id.1).map Prod.snd

/-- A simple object input must resolve either to a stock entry or a
visible object in the supplied text search state. -/
inductive SearchBound (s : TextSearchContract.State) (stock : List Name)
    (dictionary : Bool) (raw : String) : Prop where
  | standard (member : raw.toLower ∈ stock)
  | supplied (member : raw.toLower ∈ suppliedNames s dictionary)

theorem noSearchInput (a : raw.toLower ∉ stock)
    (b : raw.toLower ∉ suppliedNames s dictionary) : ¬ SearchBound s stock dictionary raw := by
  intro h
  cases h with
  | standard h => exact a h
  | supplied h => exact b h

end SQLean.SelectContract.StockCalls

namespace SQLean.SelectContract.StockCalls.Xml
open Advanced

def xml := ScalarType.catalogAtom .xml

def text : Advanced.Expr → Bool
  | .literal (.text _) | .null => true
  | _ => false

/-- The caller explicitly selects CONTENT. A DTD still forces a single
document. A prefix before a bare DOCTYPE must be a legal document prolog. -/
def content (s : String) : Bool := Id.run do
  if simpleXmlContent s then return true
  let [pre,rest] := s.splitOn "<!DOCTYPE " | return false
  return s.utf8ByteSize ≤ 65536 && simpleXmlDocument (pre ++ "<d/>") &&
    simpleXmlDocument ("<!DOCTYPE " ++ rest)

def expects (form : XmlForm) (i : Nat) : Bool :=
  match form with
  | .concat _ | .serialize .. => true
  | .root .. => i == 0
  | _ => false

def supports (form : XmlForm) (args : List Advanced.Expr) : Bool :=
  match form with
  | .concat _ | .element .. => true
  | .root .. => (args.drop 1).all text
  | .serialize _ t _ => (t.name matches .text | .varchar | .char)
  | _ => false

mutual
  /-- Untyped text is parsed as XML only in XML positions. An explicit
  XML cast is checked independently of the receiving argument type. -/
  inductive Input : Bool → Advanced.Expr → ScalarInput → Prop where
    | null : Input expected .null (.unknown true)
    | textLiteral : Input false (.literal (.text s)) (.unknown false)
    | contentLiteral (ok : content s = true) :
        Input true (.literal (.text s)) (.known ⟨xml,false⟩)
    | explicit (stock : ns.all (· == "pg_catalog") = true) (ok : content s = true) :
        Input expected (.cast (.literal (.text s)) ⟨.named ns "xml",[]⟩) (.known ⟨xml,false⟩)
    | comment (stock : builtinName path = some "xmlcomment") (operand : text e = true) :
        Input expected (.call path [e]) (.known ⟨xml,e == .null⟩)
    | form (ok : supports form es = true) (arguments : Inputs form 0 es args)
        (selected : pgFormSelection (.xml form) args (es.map pgStringLiteral) (es.map pgColumnName) = .ok sig) :
        Input expected (.pgScalar (.xml form) es) (.known sig.result)

  inductive Inputs : XmlForm → Nat → List Advanced.Expr → List ScalarInput → Prop where
    | nil : Inputs form i [] []
    | cons (value : Input (expects form i) e arg) (tail : Inputs form (i+1) es args) :
        Inputs form i (e::es) (arg::args)
end

def cursorArgs (n : Name) (args : List Advanced.Expr) : Bool := Id.run do
  let .cast (.literal (.text _)) ⟨.named ns "refcursor",[]⟩ :: rest := args | return false
  unless ns.all (· == "pg_catalog") do return false
  let flags ← match n,rest with
    | "cursor_to_xml",.literal (.int count) :: tail => do
      if count > 2147483647 then return false
      pure tail
    | "cursor_to_xmlschema",tail => pure tail
    | _,_ => return false
  return flags matches [.literal (.bool _),.literal (.bool _),.literal (.text _)]

inductive Expression : Advanced.Expr → ExactType → Prop where
  | typed (expr : Input false e (.known t)) : Expression e t
  | document (arg : Input false e (.known t)) (resolved : t.base = xml) :
      Expression (.pgScalar (.document negated) [e]) ⟨.bool,t.nullable⟩
  | xpath (stock : builtinName path = some n) (family : n = "xpath" ∨ n = "xpath_exists")
      (query : text e = true) (arg : Input true doc (.known t)) (resolved : t.base = xml) :
      Expression (.call path [e,doc]) ⟨if n == "xpath" then xml.asArray else .bool,e == .null || t.nullable⟩
  | cursor (stock : builtinName path = some n) (argsFit : cursorArgs n args = true) :
      Expression (.call path args) ⟨xml,true⟩

inductive Projection : Advanced.Query → OutputColumn → Prop where
  | single (expression : Expression e t) :
      Projection ⟨.select ⟨[.expression e alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩
        ⟨outputName e alias,t,t.base.defaultCollation⟩

end SQLean.SelectContract.StockCalls.Xml
