import SQLean.SelectContract.StockOperators
import SQLean.SelectContract.LiteralInput

namespace SQLean.SelectContract
open Advanced

private def extremum : ScalarType → Option ScalarType
  | .smallInt => some .smallInt | .int32 => some .int32 | .int64 => some .int64
  | .real => some .real | .doublePrecision => some .doublePrecision
  | .numeric _ | .negativeScaleNumeric .. => some (.numeric []) | .char _ => some (.char [])
  | .text | .name | .varchar _ => some .text
  | .date => some .date | .time _ => some (.time []) | .timeTZ _ => some (.timeTZ [])
  | .timestamp _ => some (.timestamp []) | .timestampTZ _ => some (.timestampTZ [])
  | .interval _ | .intervalRange .. => some (.interval [])
  | .catalogAtom .money => some (.catalogAtom .money)
  | _ => none

def aggregateSignature (fn : AggregateFn) (arg : ScalarType) : Option ScalarType :=
  match fn with
  | .count => some .int64
  | .min | .max => extremum arg
  | .sum => match arg with
    | .catalogAtom .money => some arg
    | .smallInt | .int32 => some .int64 | .int64 | .numeric _ | .negativeScaleNumeric .. => some (.numeric [])
    | .real => some .real | .doublePrecision => some .doublePrecision
    | .interval _ | .intervalRange .. => some (.interval []) | _ => none
  | .avg => match arg with
    | .smallInt | .int32 | .int64 | .numeric _ | .negativeScaleNumeric .. => some (.numeric [])
    | .real | .doublePrecision => some .doublePrecision
    | .interval _ | .intervalRange .. => some (.interval []) | _ => none

structure PgFormSelection where
  /-- Resolved native input types, reordered to the original lexical argument order. -/
  inputs : List ScalarType
  result : ExactType
  deriving Repr, BEq, DecidableEq

inductive PgFormError where
  | undefined | wrongType | wrongObject | syntax | badEncoding | encodingUnsupported | cannotCast | nonBoolean
  | booleanInput | invalidText | unsupported
  | inputFailure (code : String)
  | tooManyArguments
  deriving Repr, BEq, DecidableEq

def PgFormError.sqlstate : PgFormError → Option String
  | .badEncoding => some "22023" | .encodingUnsupported => some "0A000"
  | .syntax => some "42601" | .cannotCast => some "42846"
  | .wrongObject => some "42809" | .undefined => some "42883" | .wrongType | .nonBoolean => some "42804"
  | .booleanInput | .invalidText => some "22P02" | .unsupported => none
  | .inputFailure code => some code | .tooManyArguments => some "54023"

/-- These forms need the exact scalar descriptors when reached from the
executable tier. Keep their full checker result through a scalar wrapper. -/
def requiresExactScalarInput : Advanced.Expr → Bool
  | .pgScalar (.quantifiedCall .variadic ..) _ | .pgScalar (.quantifiedOperator ..) _
  | .pgScalar (.bitLiteral ..) _ | .pgScalar .collationFor _ | .pgScalar (.xml _) _ => true
  | .pgScalar (.operatorCall op _) _ => ["@@", "@@@", "!!", "<->", "&&"].contains op.symbol
  | .cast e _ | .collate e _ | .isNull e _ | .unary _ e => requiresExactScalarInput e
  | .binary _ a b | .concat a b => requiresExactScalarInput a || requiresExactScalarInput b
  | _ => false

def pgStringLiteral : Advanced.Expr → Option String
  | .literal (.text s) => some s | _ => none

/-- Preserve the source text when the function resolver treats a COLLATE
wrapper as an unknown argument. An explicit cast has its own input rule. -/
def functionStringLiteral : Advanced.Expr → Option String
  | .collate child _ => functionStringLiteral child
  | e => pgStringLiteral e

def pgColumnName : Advanced.Expr → Option Name
  | .column _ name _ => some name | _ => none

private def xmlLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def xmlSpace (c : Char) := [' ', '\t', '\n', '\r'].contains c
private def xmlChar (c : Char) := xmlSpace c || (32 ≤ c.toNat && c.toNat ≤ 126)

private def xmlEntity (input : List Char) : Option (List Char) := do
  let part ← ["amp;", "lt;", "gt;", "quot;", "apos;"].find? (fun s => s.toList.isPrefixOf input)
  return input.drop part.length

private def xmlValue : Nat → List Char → Bool
  | 0,_ => false
  | _+1,[] => true
  | n+1,'&' :: rest => (xmlEntity rest).any (xmlValue n)
  | n+1,c :: rest => xmlChar c && c != '<' && xmlValue n rest

private def xmlNamespaceUri (uri : String) : Bool :=
  let host := (uri.drop 7).toString.toList
  (uri.startsWith "http://" && !host.isEmpty &&
    host.all (fun c => xmlLetter c || c.isDigit || c == '.')) ||
    (!uri.isEmpty && uri.toList.all xmlLetter)

/-- Preserve the full qualified name in the stack. Nested rebinding and
qualified attributes are outside the single root declaration profile. -/
private def xmlQName (bound : Option String) (chars : List Char) : Option (String × List Char) := do
  let (base,rest) := chars.span (fun c => xmlLetter c || c.isDigit)
  guard (base.head?.any xmlLetter)
  if let ':' :: more := rest then
    guard (bound == some (String.ofList base))
    let (part,tail) := more.span (fun c => xmlLetter c || c.isDigit)
    guard (part.head?.any xmlLetter)
    return (String.ofList (base ++ ':' :: part),tail)
  return (String.ofList base,rest)

/-- Unqualified attribute names must be distinct within the opening tag. -/
private def xmlAttributes : Nat → List String → List Char → Option (List Char)
  | 0,_,_ => none
  | fuel+1,names,input => do
    unless input.head?.any xmlSpace do return input
    let tail := input.dropWhile xmlSpace
    unless tail.head?.any xmlLetter do return tail
    let (key,rest) := tail.span (fun c => xmlLetter c || c.isDigit)
    let name := String.ofList key
    guard (!names.contains name)
    let '=' :: q :: value := rest | none
    guard (q == '"' || q == '\'')
    let (chars,after) := value.span (· != q)
    let _ :: rest := after | none
    guard (xmlValue (chars.length+1) chars)
    if name == "xmlns" then
      guard (xmlNamespaceUri (String.ofList chars))
    xmlAttributes fuel (name :: names) rest

private def xmlDelimited (stop : List Char) (comment : Bool) : List Char → Option (List Char)
  | [] => none
  | c :: tail => do
    if stop.isPrefixOf (c :: tail) then return (c :: tail).drop stop.length
    guard (xmlChar c && !(comment && c == '-' && tail.head? == some '-'))
    xmlDelimited stop comment tail

/-- Scan balanced XML without expanding general entities. A document has
one root and only whitespace, comments or instructions outside it. The
separate content judgment permits character data and sibling elements. -/
private def scanXml (document : Bool) (bound : Option String) : Nat → List Char → List String → Bool → Bool
  | 0,_,_,_ => false
  | _+1,[],stack,root => (!document || root) && stack.isEmpty
  | fuel+1,'<' :: '!' :: '-' :: '-' :: input,stack,root =>
    (xmlDelimited "-->".toList true input).any fun tail => scanXml document bound fuel tail stack root
  | fuel+1,'<' :: '?' :: input,stack,root =>
    let (name,rest) := input.span (fun c => xmlLetter c || c.isDigit)
    name.head?.any xmlLetter && (String.ofList name).toLower != "xml" &&
      (rest.head?.any xmlSpace || "?>".toList.isPrefixOf rest) &&
      (xmlDelimited "?>".toList false rest).any fun tail => scanXml document bound fuel tail stack root
  | fuel+1,'<' :: '!' :: input,stack,root =>
    (!document || !stack.isEmpty) && "[CDATA[".toList.isPrefixOf input &&
      (xmlDelimited "]]>".toList false (input.drop 7)).any fun tail => scanXml document bound fuel tail stack root
  | fuel+1,'<' :: '/' :: input,tag :: rest,root =>
    match xmlQName bound input with
    | some (name,'>' :: tail) => name == tag && scanXml document bound fuel tail rest root
    | _ => false
  | fuel+1,'<' :: input,stack,root =>
    if (document && stack.isEmpty && root) || stack.length ≥ 128 then false else
      match xmlQName bound input with
      | none => false
      | some (name,tail) =>
        match xmlAttributes 64 [] tail with
        | some ('/' :: '>' :: tail) => scanXml document bound fuel tail stack true
        | some ('>' :: tail) => scanXml document bound fuel tail (name :: stack) true
        | _ => false
  | fuel+1,'&' :: input,stack,root =>
    (!document || !stack.isEmpty) && (xmlEntity input).any fun tail => scanXml document bound fuel tail stack root
  | _+1,']' :: ']' :: '>' :: _,_,_ => false
  | fuel+1,c :: input,stack,root =>
    (xmlSpace c || ((!document || !stack.isEmpty) && xmlChar c && c != '<')) &&
      scanXml document bound fuel input stack root

/-- Fixed declaration grammar, UTF8 input only. Neither external nor
internal DTD subsets are resolved. -/
private def xmlDocumentBody (s : String) : Option (List Char) := do
  let mut body := s.toList
  if s.startsWith "<?xml " then
    let (parts,tail) := (body.drop 6).span (· != '?')
    let '?' :: '>' :: tail := tail | none
    let version :: options := (String.ofList parts).splitOn " " | none
    guard (["version=\"1.0\"","version=\"1.1\""].contains version)
    let options := if options.head? == some "encoding=\"UTF-8\"" then options.drop 1 else options
    guard (options.isEmpty || options == ["standalone=\"yes\""] || options == ["standalone=\"no\""])
    body := tail
  if "<!DOCTYPE ".toList.isPrefixOf body then
    let (name,rest) := (body.drop 10).span (fun c => xmlLetter c || c.isDigit)
    let '>' :: rest := rest | none
    guard (name.head?.any xmlLetter && ('<' :: name).isPrefixOf rest)
    body := rest
  return body

/-- A single namespace binding in the first attribute of the document
element is in scope for the element itself and all descendants. Validate
the binding before passing the remaining attributes to the common scan. -/
private def rootNamespace (body : List Char) : Option (String × List Char) := do
  let '<' :: chars := body | none
  let (tag,rest) := chars.span (fun c => xmlLetter c || c.isDigit || c == ':')
  guard (" xmlns:".toList.isPrefixOf rest)
  let (key,after) := (rest.drop 7).span (fun c => xmlLetter c || c.isDigit)
  let ns := String.ofList key
  guard (key.head?.any xmlLetter && !ns.toLower.startsWith "xml")
  let (_,[]) ← xmlQName (some ns) tag | none
  let '=' :: q :: raw := after | none
  guard (q == '"' || q == '\'')
  let (value,remaining) := raw.span (· != q)
  guard (xmlNamespaceUri (String.ofList value))
  let _ :: tail := remaining | none
  guard (tail.head?.any (fun c => xmlSpace c || c == '>' || c == '/'))
  return (ns,'<' :: (tag ++ tail))

def simpleXmlDocument (s : String) : Bool :=
  s.utf8ByteSize ≤ 65536 && (xmlDocumentBody s).any fun body =>
    match rootNamespace body with
    | some (ns,rest) => scanXml true (some ns) (s.length+1) rest [] false
    | none => scanXml true none (s.length+1) body [] false

/-- Session-dependent fragments are admitted separately by the initial
catalog with xmloption=CONTENT. -/
def simpleXmlContent (s : String) : Bool :=
  simpleXmlDocument s || (s.utf8ByteSize ≤ 65536 && scanXml false none (s.length+1) s.toList [] false)

private def unaryOverloads (types : List ScalarType) := types.map fun t => FunctionOverload.mk [t] t

private def timezoneOverloads : List FunctionOverload := [.text,.interval []].flatMap fun zone =>
  [⟨[zone,.timestamp []],.timestampTZ []⟩, ⟨[zone,.timestampTZ []],.timestamp []⟩,
   ⟨[zone,.timeTZ []],.timeTZ []⟩]

private def periodOverloads : List FunctionOverload :=
  [FunctionOverload.mk (List.replicate 4 (.timeTZ [])) .bool] ++
  [.time [],.timestamp [],.timestampTZ []].flatMap fun t =>
    [t,.interval []].flatMap fun x => [t,.interval []].map fun y => ⟨[t,x,t,y],.bool⟩

private def resolveStock (candidates : List FunctionOverload) (args : List ScalarInput) :
    Except PgFormError FunctionOverload :=
  match resolveOverload candidates args with
  | some found => .ok found
  | none =>
    if candidates.any (fun c => c.inputs.length == args.length && (args.zip c.inputs).all (fun (i,t) => acceptsInput i t))
      then .error .unsupported else .error .undefined

/-- Input functions for unknown strings run during analysis, even in a branch
which cannot be evaluated. Already typed expressions retain their run-time
conversion boundary. Array input consumes the entire literal as one value. -/
def commonLiteralInputs (target : ScalarType) : List (Option String) → LiteralInput.Outcome
  | [] => .accepted
  | none :: rest => commonLiteralInputs target rest
  | some text :: rest =>
    match LiteralInput.classify target.unmodified text with
    | .accepted => commonLiteralInputs target rest
    | other => other

/-- In a quantified comparison the operator takes one element on the
right, whereas the unknown input string denotes the whole array. -/
def comparisonLiteralInputs (inputs : List ScalarType) (quantified : Bool)
    (left right : Option String) : LiteralInput.Outcome :=
  match inputs with
  | [a,b] =>
    match commonLiteralInputs a [left] with
    | .accepted => commonLiteralInputs (if quantified then b.asArray else b) [right]
    | other => other
  | _ => .outside

/-- A raw ARRAY constructor accepts vector targets. Preserve the vector
OID on the container, while checking every member at its element OID. This
does not introduce a cast from an expression of an ordinary array type. -/
def vectorElement? : ScalarType → Option ScalarType
  | .catalogAtom .int2vector => some .smallInt
  | .catalogAtom .oidvector => some (.catalogAtom .oid)
  | _ => none

def constructorElement (target : ScalarType) : ScalarType :=
  (vectorElement? target).getD target.arrayElement

def arrayLiteralInputs (target : ScalarType) (inputs : List ScalarInput)
    (texts : List (Option String)) : LiteralInput.Outcome :=
  commonLiteralInputs (if inputs.any (fun i => i.base.any ScalarType.isArray) then target
    else constructorElement target) texts

/-- A simple CASE compares each WHEN expression to its operand. PostgreSQL
resolves an unknown operand as text. A searched CASE coerces WHEN to bool. -/
def caseLiteralInputs (operand : Option ScalarInput) (conditions : List (Option String))
    (target : ScalarType) (otherwise : Option String) (results : List (Option String)) :
    LiteralInput.Outcome :=
  let conditionType := match operand with
    | none => ScalarType.bool
    | some value => value.base.getD .text
  match commonLiteralInputs conditionType conditions with
  | .accepted => commonLiteralInputs target (otherwise :: results)
  | other => other

/-- A selected input OID, rather than the final result type, determines
each unknown argument's input function. -/
def positionalLiteralInputs : List ScalarType → List (Option String) → LiteralInput.Outcome
  | [], [] => .accepted
  | t :: ts, s :: ss =>
      match commonLiteralInputs t [s] with
      | .accepted => positionalLiteralInputs ts ss
      | other => other
  | _, _ => .outside

/-- libxml can report a namespace warning without an XML syntax error.
For a single empty element, validate the QName lexically even if the prefix
is unbound. A default namespace may contain an escaped less-than sign.
The XPath program and its namespace lookup are execution inputs. -/
private def xpathXmlDocument (text : String) : Bool := Id.run do
  if simpleXmlDocument text then return true
  unless text.utf8ByteSize ≤ 65536 && text.startsWith "<" && text.endsWith "/>" do return false
  let tag := ((text.drop 1).dropEnd 2).toString
  if let [name,valueText] := tag.splitOn " xmlns=" then
    let delim :: value := valueText.toList | return false
    unless delim == '\'' || delim == '"' do return false
    let (raw,rest) := value.span (· != delim)
    return rest == [delim] && !name.isEmpty && name.toList.all xmlLetter &&
      raw.contains '&' && xmlValue (raw.length+1) raw
  let [prefixName,localName] := tag.splitOn ":" | return false
  return [prefixName,localName].all (fun n => !n.isEmpty && n.toList.all xmlLetter)

/-- A type-name call with an unknown argument requires a direct Const.
COLLATE retains the unknown type but turns the operand into a CollateExpr. -/
def castOperand : Advanced.Expr → Bool
  | .literal _ | .null => true
  | _ => false

def functionLiteralInputs (callee : List Name) (inputs : List ScalarInput)
    (texts : List (Option String)) (direct : Bool) : LiteralInput.Outcome := Id.run do
  if builtinName callee == some "tsquery" && !direct && (inputs matches [.unknown _]) then
    return .refused "42883"
  if texts.all Option.isNone then return .accepted
  let some name := builtinName callee | return .outside
  if ["format", "pg_typeof", "json_build_array", "jsonb_build_array",
      "jsonb_build_object", "json_build_object", "concat", "concat_ws", "num_nulls",
      "num_nonnulls"].contains name then return .accepted
  let some selected := scalarCallOverload name inputs | return .outside
  if name == "xpath" then
    if let path :: some doc :: rest := texts then
      unless xpathXmlDocument doc do return .outside
      return positionalLiteralInputs selected.inputs (path :: none :: rest)
  return positionalLiteralInputs selected.inputs texts

/-- Argument binding separately checks uniqueness, positional order and
names. Omitted defaults do not have a source spelling to convert. -/
def intervalLiteralInputs (names : List (Option Name)) (texts : List (Option String)) :
    LiteralInput.Outcome :=
  let targets := names.zipIdx.map fun (name,i) =>
    if name == some "secs" || (name.isNone && i == 6) then ScalarType.doublePrecision else .int32
  positionalLiteralInputs targets texts

def substringLiteralInputs (form : SubstringForm) (types : List ScalarType)
    (texts : List (Option String)) : LiteralInput.Outcome :=
  positionalLiteralInputs types (match form,texts with
    | .forOnly, [subject,len] => [subject,none,len]
    | .forFrom, [subject,len,start] => [subject,start,len]
    | _, args => args)

/-- In an ordinary binary comparison, PostgreSQL first tries the exact
operator at the known operand's OID on both sides. Coercing the opposite
string constant invokes the input function without the column typmod. -/
def literalComparisonInput (op : BinOp) (left right : Option String)
    (ta tb : ExprType) : LiteralInput.Outcome := Id.run do
  unless [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op do return .outside
  let some (s,base) := (match left,right,ta,tb with
    | some s, none, _, some b => some (s,b.base.unmodified)
    | none, some s, some a, _ => some (s,a.base.unmodified)
    | _, _, _, _ => none) | return .outside
  unless base.singleRange?.isSome || (base.isArray && base.orderable) ||
      (match base with | .catalogAtom atom => atom.stockInput && atom != .regtype && base.orderable | _ => false) ||
      equalityCatalog.any (fun f => f.inputs == [base,base]) do return .outside
  return LiteralInput.classify base s

/-- Both the range operators and homogeneous numeric operators take the
unknown constant at the known partner's OID, without typmods. Input conversion
is an analysis step. Division by zero and overflow during execution are not. -/
def arithmeticInput (op : BinOp) (left right : Option String)
    (ta tb : ExprType) : Option (ScalarType × LiteralInput.Outcome) := do
  let (s,base) ← match left,right,ta,tb with
    | some s, none, _, some b => some (s,b.base)
    | none, some s, some a, _ => some (s,a.base)
    | _, _, _, _ => none
  let target := base.unmodified
  if target.singleRange?.isSome then
    guard ([BinOp.add, .sub, .mul].contains op)
  else
    guard (target.numericRank.isSome && [BinOp.add, .sub, .mul, .div, .mod].contains op)
    if op == .mod then guard (target != .real && target != .doublePrecision)
  return (target, LiteralInput.classify target s)

def literalArithmeticSignature (op : BinOp) (left right : Option String)
    (ta tb : ExprType) : Option ScalarType := do
  let (target,.accepted) ← arithmeticInput op left right ta tb | none
  return target

private def checkedUnknowns (args : List ScalarInput) (texts : List (Option String)) (targets : List ScalarType) : Bool :=
  (args.zip (texts.zip targets)).all fun (a,text,t) =>
    match a with
    | .known _ | .unknown true => true
    | .unknown false =>
      t.isString || text.any (fun s => LiteralInput.classify t.unmodified s == .accepted)

/-- With SQL VARIADIC the parser disables argument expansion. The final
parameter of these pg_proc entries is "any", so its argument must itself
have an array type. A bare unknown has no array OID. Vector types also
have a native element type. They retain their own OID in the signature. -/
private def variadicArray (arg : ScalarInput) : Except PgFormError ScalarType := do
  let some typ := arg.base | throw .wrongType
  match typ with
  | .array _ | .catalogAtom .oidvector | .catalogAtom .int2vector => return typ
  | .catalogAtom .anyarray => throw .unsupported
  | _ => throw .wrongType

/-- Each of these stock signatures requires anyarray in position one.
An unknown literal can need polymorphic resolution. Leave catalog atoms
to the catalog checker because PostgreSQL also has vector types. -/
private def nonArrayDimensionArgument (path : List Name) (args : List ScalarInput) : Bool :=
  match builtinName path, args with
  | some fn, first :: rest =>
    let signature :=
      (["array_ndims","array_dims","cardinality"].contains fn && rest.isEmpty) ||
      (["array_length","array_lower","array_upper"].contains fn && rest.length == 1)
    signature && first.base.any fun t =>
      match t with
      | .array _ | .catalogAtom _ => false
      | _ => true
  | _, _ => false

/-- A failed stock binding precedes contextual literal conversion. An
explicit cast has already been checked by the argument traversal. Do not
reject catalog-specific conversions or vector types outside this profile. -/
def stockCallFailure? (path : List Name) (args : List ScalarInput) : Option (String × String) := do
  if nonArrayDimensionArgument path args then
    return ⟨"42883","The first argument of this array function must have an array type"⟩
  let name ← builtinName path
  if rankedCatalogCalls name args matches _ :: _ :: _ then
    return ⟨"42725","More than one stock function matches the supplied argument types"⟩
  if fixedTextNumericFunction name then
    if args.length > 100 then
      return ⟨"54023","A function call cannot have more than 100 arguments"⟩
    -- Called only after selection fails. A nonempty candidate list before
    -- ranking means ambiguity. In particular to_char(NULL, true) has no
    -- candidate, whereas a text mask leaves multiple first-argument types.
    let catalog := if functionNames.contains name then functionCatalog name else generatedOverloads name
    if catalog.any (FunctionOverload.accepts args) then
      return ⟨"42725","The unknown inputs do not select a unique stock overload"⟩
    return ⟨"42883","No stock text or numeric function accepts these arguments"⟩
  if (jsonKeyTypes name).isSome then
    if args.length > 100 then
      return ⟨"54023","A function call cannot have more than 100 arguments"⟩
    return ⟨"42883","No stock JSON key or path function accepts these arguments"⟩
  guard (["array_cat","array_replace","array_append","array_prepend","to_json","to_jsonb","jsonb_insert","jsonb_set_lax",
          "jsonb_delete_path","jsonb_strip_nulls","jsonb_pretty","jsonb_object","jsonb_exists"].contains name)
  guard (!args.any fun a => a.base.any fun t => t.arrayElement matches .catalogAtom _)
  match name, args with
  | "to_json", [.unknown _] | "to_jsonb", [.unknown _] =>
    return ⟨"42804","An unknown input does not determine the polymorphic JSON argument type"⟩
  | "array_append", [.unknown _,x] | "array_prepend", [x,.unknown _] =>
    if x.base.any ScalarType.isArray then
      return ⟨"42704","The supplied element has no corresponding array type"⟩
  | "array_replace", [.unknown _,x,y] =>
    -- When the element itself is an array the required array-of-array
    -- OID does not exist. PostgreSQL stores multidimensional arrays under
    -- the OID of a single array, independently of their dimensions.
    if (conditionalBase [x,y]).any ScalarType.isArray then
      return ⟨"42704","The replacement element has no corresponding array type"⟩
  | _, _ => pure ()
  return ⟨"42883","No stock array or JSON function accepts these arguments"⟩

/-- Every pg_catalog overload of these names has provariadic = 0.
An explicit VARIADIC clause suppresses expansion during lookup and
leaves these fixed signatures eligible, including any default arguments.
The catalog check covers every declaration under each name. -/
def fixedArrayJsonFunction (name : Name) : Bool :=
  ["cardinality", "array_ndims", "array_dims", "array_length", "array_lower", "array_upper",
   "array_cat", "array_append", "array_prepend", "array_remove", "array_replace", "array_position",
   "array_positions", "array_to_string", "string_to_array", "array_fill", "to_json", "to_jsonb",
   "array_to_json", "jsonb_delete_path", "jsonb_strip_nulls", "jsonb_insert", "jsonb_set_lax",
   "jsonb_set", "jsonb_pretty", "jsonb_object", "jsonb_exists"].contains name

private def variadicInputs (args : List ScalarInput) (texts : List (Option String))
    (targets : List ScalarType) (result : ExactType) : Except PgFormError PgFormSelection := do
  -- Unknown literals run the selected input functions in argument order.
  -- A literal key may require either text or text[] input.
  unless (args.zip texts).all (fun (a,s) => a != .unknown false || s.isSome) do throw .unsupported
  match positionalLiteralInputs targets texts with
  | .accepted => return ⟨targets,result⟩
  | .refused state => throw (.inputFailure state)
  | .outside => throw .unsupported

/-- Ordinary positional calls and explicitly marked calls consider the same
overloads for these fixed signatures. Convert literals after ranking. -/
def fixedCallSelection (path : List Name) (args : List ScalarInput) (texts : List (Option String)) :
    Except PgFormError PgFormSelection := do
  let some name := builtinName path | throw .unsupported
  unless args.length == texts.length && (fixedArrayJsonFunction name || fixedTextNumericFunction name) do
    throw .unsupported
  if args.length > 100 then throw .tooManyArguments
  let some selected := scalarCallOverload name args
    | match stockCallFailure? path args with
      | some (code,_) => throw (.inputFailure code)
      | none => throw .unsupported
  let some result := callSignature path args | throw .unsupported
  variadicInputs args texts selected.inputs result

/-- Resolve the stored signatures before checking the array argument.
JSON object key count and format-string substitutions are execution checks.
FORMAT treats a null array like an empty list, unlike CONCAT and the JSON
constructors. Its single TEXT overload does not take a variadic argument. -/
private def variadicForm (path : List Name) (args : List ScalarInput) (texts : List (Option String)) :
    Except PgFormError PgFormSelection := do
  let some name := builtinName path | throw .unsupported
  if (jsonKeyTypes name).isSome then
    if args.length > 100 then throw .tooManyArguments
    let some selected := jsonKeyOverload name true args | throw .undefined
    return ← variadicInputs args texts selected.inputs ⟨selected.output,true⟩
  if fixedArrayJsonFunction name || fixedTextNumericFunction name then
    return ← fixedCallSelection path args texts
  -- The generated table excludes every name with a variadic or defaulted
  -- competitor. Disabling expansion preserves the ordinary ranking.
  -- An empty candidate list in this filtered inventory is inconclusive.
  if !(exactBuiltinCatalog name).isEmpty then
    if args.length > 100 then throw .tooManyArguments
    let some fact := generatedCallOverload name args
      | if rankedCatalogCalls name args matches _ :: _ :: _ then throw (.inputFailure "42725")
        else throw .unsupported
    return ← variadicInputs args texts fact.inputs ⟨fact.output,true⟩
  if args.isEmpty || args.length > 100 then throw .unsupported
  if name == "format" || name == "concat_ws" then
    let first :: rest := args | throw .unsupported
    unless acceptsInput first .text do throw .undefined
    if name == "format" && rest.isEmpty then return ⟨[.text],⟨.text,first.nullable⟩⟩
    let [last] := rest | throw .undefined
    let t ← variadicArray last
    return ⟨[.text,t],⟨.text,first.nullable || (name == "concat_ws" && last.nullable)⟩⟩
  let result ← match name with
    | "num_nulls" | "num_nonnulls" => pure ScalarType.int32
    | "concat" => pure .text
    | "json_build_array" | "json_build_object" => pure .json
    | "jsonb_build_array" | "jsonb_build_object" => pure .jsonb
    | _ => throw .unsupported
  let [last] := args | throw .undefined
  return ⟨[← variadicArray last],⟨result,last.nullable⟩⟩

private def escapedPattern (insensitive : Bool) (subject p e : ScalarInput) : Except PgFormError FunctionOverload := do
  let escape ← resolveStock [⟨[.text,.text],.text⟩,⟨[.bytea,.bytea],.bytea⟩] [p,e]
  let normalized : ScalarInput := .known ⟨escape.output,p.nullable || e.nullable⟩
  if !insensitive && escape.output == .bytea && acceptsInput subject .bytea then return ⟨[.bytea,.bytea,.bytea],.bool⟩
  let matchOp ← resolveStock stringMatchOverloads [subject,normalized]
  let [left,_] := matchOp.inputs | throw .unsupported
  return ⟨left :: escape.inputs,.bool⟩

private def requireXml (arg : ScalarInput) (literal : Option String) : Except PgFormError Unit :=
  match arg with
  | .known t => unless t.base == .catalogAtom .xml do throw .wrongType
  | .unknown true => pure ()
  | .unknown false => unless literal.any simpleXmlDocument do throw .unsupported

private def xmlNameSupported (n : Name) : Bool :=
  !n.isEmpty && n.utf8ByteSize ≤ 63 && !n.contains '\x00'

private def xmlNames (labels columns : List (Option Name)) : Except PgFormError (List Name) := do
  unless labels.length ≤ columns.length do throw .unsupported
  (labels.zip columns).mapM fun (alias,column) =>
    match alias.orElse (fun _ => column) with
    | some n => if xmlNameSupported n then pure n else throw .unsupported
    | none => throw .syntax

private def selectXml (form : XmlForm) (args : List ScalarInput) (texts columns : List (Option String)) :
    Except PgFormError PgFormSelection := do
  let xml := ScalarType.catalogAtom .xml
  let inputs := args.map fun a => a.base.getD .text
  match form,args,texts with
  | .existsPath ..,[path,doc],[_,text] =>
    unless acceptsInput path .text && acceptsInput doc xml do throw .undefined
    requireXml doc text
    return ⟨[.text,xml],⟨.bool,path.nullable || doc.nullable⟩⟩
  | .parse ..,[arg],_ => return ⟨[.text],⟨xml,arg.nullable⟩⟩
  | .serialize _ target _,[arg],[text] =>
    requireXml arg text
    unless decide (DataTypeWellFormed target) do throw .unsupported
    let some typ := concreteType target | throw .unsupported
    unless typ.isString do throw .cannotCast
    return ⟨[xml],⟨typ,arg.nullable⟩⟩
  | .element tag attrs _,_,_ =>
    unless xmlNameSupported tag do throw .unsupported
    let names ← xmlNames attrs columns
    unless names.Nodup do throw .syntax
    return ⟨inputs,⟨xml,false⟩⟩
  | .forest labels,_,_ =>
    if labels.isEmpty then throw .unsupported
    let _ ← xmlNames labels columns
    return ⟨inputs,⟨xml,args.all ScalarInput.nullable⟩⟩
  | .concat _,_,_ =>
    if args.isEmpty then throw .unsupported
    for (arg,text) in args.zip texts do requireXml arg text
    return ⟨List.replicate args.length xml,⟨xml,args.all ScalarInput.nullable⟩⟩
  | .pi tag _,_,_ =>
    unless xmlNameSupported tag do throw .unsupported
    return ⟨List.replicate args.length .text,⟨xml,args.any ScalarInput.nullable⟩⟩
  | .root ..,arg :: version,text :: _ =>
    requireXml arg text
    return ⟨xml :: List.replicate version.length .text,⟨xml,arg.nullable⟩⟩
  | _,_,_ => throw .unsupported

private def jsonEncoding (format : JsonFormat) : Except PgFormError (Option String) :=
  match format with
  | .json (some encoding) =>
    if ["utf8","utf16","utf32"].contains encoding.toLower then .ok (some encoding.toLower)
    else .error .badEncoding
  | _ => .ok none

private def jsonValueTarget (format : JsonFormat) (arg : ScalarInput) : Except PgFormError ScalarType := do
  let source := arg.base.getD .text
  if format == .omitted then return source
  let encoding ← jsonEncoding format
  if encoding.isSome && source != .bytea then throw .wrongType
  -- FORMAT JSON contributes its noncollatable parsed JSON value to the constructor.
  if source.isString || source == .bytea || source == .json || source == .jsonb then return .json
  throw .wrongType

private def jsonObjectTargets : List (JsonPairNotation × JsonFormat) → List ScalarInput →
    Except PgFormError (List ScalarType)
  | [], [] => .ok []
  | (_,format) :: fields, key :: value :: args => do
      let valueTarget ← jsonValueTarget format value
      return key.base.getD .text :: valueTarget :: (← jsonObjectTargets fields args)
  | _,_ => .error .unsupported

private def jsonResult (args : List ScalarInput) (returning : Option JsonReturning) : Except PgFormError ScalarType := do
  let some output := returning | return if args.any (fun a => a.base == some .jsonb) then .jsonb else .json
  if output.written.isSome then throw .unsupported
  let encoding ← jsonEncoding output.format
  unless decide (DataTypeWellFormed output.type) do throw .unsupported
  let some typ := concreteType output.type | throw .unsupported
  if let some enc := encoding then
    unless typ == .bytea && enc == "utf8" do throw .encodingUnsupported
  if typ.isString || typ == .json || typ == .jsonb || typ == .bytea then return typ
  throw .cannotCast

private def selectJsonConstructor (form : JsonConstructor) (args : List ScalarInput) : Except PgFormError PgFormSelection := do
  let (inputs,output) ← match form with
    | .array formats nulls out => do
      if formats.isEmpty && nulls.isSome then throw .unsupported
      let inputs ← (formats.zip args).mapM fun (format,arg) => jsonValueTarget format arg
      pure (inputs,out)
    | .object fields nulls keys out => do
      if fields.isEmpty && (nulls.isSome || keys != .omitted) then throw .unsupported
      let inputs ← jsonObjectTargets fields args
      pure (inputs,out)
  return ⟨inputs,⟨← jsonResult args output,false⟩⟩

/-- A pair of signed decimal int32 coordinates is a finite, representable
subset of PostgreSQL point_in, with matching optional outer parentheses. -/
def pointLiteral (s : String) : Bool := Id.run do
  let raw := s.trimAscii.toString
  let raw := if raw.startsWith "(" && raw.endsWith ")" then ((raw.drop 1).dropEnd 1).toString else raw
  let [x,y] := raw.splitOn "," | return false
  let finite := fun (coordinate : String) => coordinate.trimAscii.toString.toInt?.any (fun i => i.natAbs < 2147483648)
  return finite x && finite y

private def exactOperator (op : ExpressionOperator) (args : List ScalarInput)
    (texts : List (Option String)) : Except PgFormError PgFormSelection := do
  unless op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"] do throw .unsupported
  let symbol := if op.symbol == "!=" then "<>" else op.symbol
  let types ← match args with
    | [.known a,.unknown _] => pure [a.base.unmodified,a.base.unmodified]
    | [.unknown _,.known b] => pure [b.base.unmodified,b.base.unmodified]
    | _ => match args.mapM (fun a => a.base.map ScalarType.unmodified) with
      | none => throw .unsupported | some known => pure known
  if op.qualifiers == ["pg_catalog"] && !stockOperatorNames.contains symbol then throw .undefined
  if let [left,right] := args then
    if (symbol == "@?" || symbol == "@@") &&
        (symbol == "@?" || left.base.isSome || right.base.isSome) &&
        acceptsInput left .jsonb && acceptsInput right (.catalogAtom .jsonpath) then
      let targets := [ScalarType.jsonb,.catalogAtom .jsonpath]
      unless checkedUnknowns args texts targets do throw .unsupported
      return ⟨targets, ⟨.bool,true⟩⟩
  if let [a,b] := types then
    if ["<<",">>","&<","&>","-|-"].contains symbol && a.sameRangeFamily b &&
        checkedUnknowns args texts types then
      return ⟨types, ⟨.bool, args.any ScalarInput.nullable⟩⟩
  let some selected := (exactOperatorCatalog symbol).find? (·.inputs == types) | throw .unsupported
  -- Several geometric intersections and JSON field accessors may produce NULL
  -- from non-NULL input. Restrict the stronger bound to total integer results.
  unless (args.zip (texts.zip types)).all (fun (a,raw,t) => match a with
    | .unknown false => if t == .catalogAtom .point then raw.any pointLiteral else checkedUnknowns [a] [raw] [t]
    | _ => true) do throw .unsupported
  let primitive := types.all (fun t => [.smallInt,.int32,.int64].contains t) ||
    (types == [.catalogAtom .point,.catalogAtom .point] && symbol == "<->")
  return ⟨selected.inputs,⟨selected.output,!primitive || args.any ScalarInput.nullable⟩⟩

/-- PostgreSQL 16's stock BooleanTest coercion, operator signatures, and SQL-syntax
function signatures. The result describes parse analysis; data-dependent evaluation
(e.g. a zone name, regular expression, or arithmetic overflow) is a separate step. -/
def pgFormSelection (form : PgScalarForm) (args : List ScalarInput) (texts : List (Option String))
    (columns : List (Option Name) := []) :
    Except PgFormError PgFormSelection := do
  if args.length != form.arity || args.length != texts.length then throw .unsupported
  if let .orderedCall .. := form then throw .unsupported
  if let .recordStar _ := form then throw .unsupported
  if let .quantifiedCall .variadic path labels [] := form then
    unless labels.all Option.isNone do throw .unsupported
    return ← variadicForm path args texts
  if let .bitLiteral hex digits := form then
    let allowed := if hex then "0123456789abcdefABCDEF" else "01"
    unless digits.toList.all allowed.toList.contains do throw .invalidText
    return ⟨[],⟨.bit [],false⟩⟩
  if form == .collationFor then
    let [arg] := args | throw .unsupported
    -- pg_collation_for(any) permits a bare unknown and returns NULL.
    let some t := arg.base | return ⟨[.text],⟨.text,true⟩⟩
    unless t.collatable do throw .unsupported
    return ⟨[t],⟨.text,true⟩⟩
  if let .jsonArrayQuery format result := form then
    let [value] := args | throw .unsupported
    let input ← jsonValueTarget format value
    return ⟨[input],⟨← jsonResult args result,true⟩⟩
  if let .treat target := form then
    let [.known value] := args | throw .unsupported
    let some result := concreteType target.base | throw .unsupported
    unless target.base.name matches .smallInt | .int | .bigInt | .real | .doublePrecision | .numeric | .text do
      throw .unsupported
    unless value.base.numericRank.isSome && (result.numericRank.isSome || result == .text) do throw .unsupported
    return ⟨[value.base],⟨result.unmodified,value.nullable⟩⟩
  if let .symmetricBetween _ := form then
    let [a,b,c] := args | throw .unsupported
    let [atxt,btxt,ctxt] := texts | throw .unsupported
    let lower ← exactOperator ⟨[],">=",false⟩ [a,b] [atxt,btxt]
    let upper ← exactOperator ⟨[],"<=",false⟩ [a,c] [atxt,ctxt]
    let _ ← exactOperator ⟨[],"<=",false⟩ [a,b] [atxt,btxt]
    let _ ← exactOperator ⟨[],">=",false⟩ [a,c] [atxt,ctxt]
    let [first,lo] := lower.inputs | throw .unsupported
    let [again,hi] := upper.inputs | throw .unsupported
    unless first == again do throw .unsupported
    return ⟨[first,lo,hi],⟨.bool,args.any ScalarInput.nullable⟩⟩
  if let .quantifiedOperator op _ subquery := form then
    let [left, right] := args | throw .unsupported
    if !subquery && right.base.isNone then
      -- The exact match uses the known left OID for the right element.
      -- make_scalar_array_op checks the operator result before converting
      -- the unknown literal to an array, even for malformed array text.
      let some t := left.base | throw .unsupported
      let signature ← exactOperator op [left,.known ⟨t,true⟩] [none,none]
      unless signature.result.base == .bool do throw .wrongObject
      let [l,r] := signature.inputs | throw .unsupported
      let [_,raw] := texts | throw .unsupported
      unless right.nullable || raw.any (fun s => LiteralInput.classify r.asArray s == .accepted) do
        throw .unsupported
      return ⟨[l,r.asArray],⟨.bool,true⟩⟩
    let element ← if subquery then pure right else match right with
      | .known ⟨.array t,_⟩ => pure (.known ⟨t,true⟩)
      | .known _ => throw .wrongObject
      | .unknown _ => throw .unsupported
    let signature ← exactOperator op [left,element] texts
    unless signature.result.base == .bool do throw (if subquery then .wrongType else .wrongObject)
    let [l,r] := signature.inputs | throw .unsupported
    return ⟨[l, if subquery then r else r.asArray], ⟨.bool,true⟩⟩
  if let .operatorCall op _ := form then return ← exactOperator op args texts
  if let .jsonConstruct ctor := form then return ← selectJsonConstructor ctor args
  if let .xml xml := form then return ← selectXml xml args texts columns
  if let .booleanTest .. := form then
    match args,texts with
    | [.known t],_ => unless t.base == .bool do throw .nonBoolean
    | [.unknown true],_ => pure ()
    | [.unknown false],[some text] => unless LiteralInput.boolean text do throw .booleanInput
    | _,_ => throw .unsupported
    return ⟨[.bool],⟨.bool,false⟩⟩
  if let .document _ := form then
    match args,texts with
    | [.known t],_ => unless t.base == .catalogAtom .xml do throw .wrongType
    | [.unknown true],_ => pure ()
    | [.unknown false],[some s] => unless simpleXmlDocument s do throw .unsupported
    | _,_ => throw .unsupported
    return ⟨[.catalogAtom .xml],⟨.bool,args.any ScalarInput.nullable⟩⟩
  if let .jsonTest .. := form then
    let [arg] := args | throw .unsupported
    let target ← match arg.base with
      | none => pure ScalarType.text
      | some t =>
        if t.isString then pure .text
        else if t == .json || t == .jsonb || t == .bytea then pure t
        else throw .wrongType
    return ⟨[target],⟨.bool,arg.nullable⟩⟩
  let selected ← match form,args with
    | .position,_ => resolveStock ([ScalarType.text,.bytea,.bit []].map fun t => ⟨[t,t],.int32⟩) args
    | .overlay count,_ => resolveStock ([ScalarType.text,.bytea,.bit []].map fun t =>
        ⟨[t,t,.int32] ++ (if count then [.int32] else []),t⟩) args
    | .normalize _,_ => resolveStock [⟨[.text],.text⟩] args
    | .normalized ..,_ => resolveStock [⟨[.text],.bool⟩] args
    | .atTimeZone,[moment,zone] => do
      let f ← resolveStock timezoneOverloads [zone,moment]
      pure {f with inputs:=f.inputs.reverse}
    | .exponent,_ => resolveStock [⟨[.numeric [],.numeric []],.numeric []⟩,⟨[.doublePrecision,.doublePrecision],.doublePrecision⟩] args
    | .complement,[arg] =>
      if arg.base.isNone then throw .unsupported
      else resolveStock (unaryOverloads [.smallInt,.int32,.int64,.bit [],.catalogAtom .inet]) args
    | .absolute,_ => resolveStock (unaryOverloads [.smallInt,.int32,.int64,.real,.doublePrecision,.numeric []]) args
    | .squareRoot,_ | .cubeRoot,_ => resolveStock (unaryOverloads [.doublePrecision]) args
    | .periodOverlaps,_ => resolveStock periodOverloads args
    | .escapedLike insensitive _,[x,p,e] => escapedPattern insensitive x p e
    | .similar _ _,head :: rest => do
      unless rest.all (fun a => acceptsInput a .text) do throw .undefined
      let re ← resolveStock stringMatchOverloads [head,.known ⟨.text,false⟩]
      let [left,_] := re.inputs | throw .unsupported
      pure ⟨left :: List.replicate rest.length .text,.bool⟩
    | _,_ => throw .unsupported
  unless checkedUnknowns args texts selected.inputs do throw .unsupported
  return ⟨selected.inputs,⟨selected.output,args.any ScalarInput.nullable⟩⟩

end SQLean.SelectContract
