import SQLean.SelectContract.StockOperators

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
  | _ => none

def aggregateSignature (fn : AggregateFn) (arg : ScalarType) : Option ScalarType :=
  match fn with
  | .count => some .int64
  | .min | .max => extremum arg
  | .sum => match arg with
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
  | undefined | wrongType | wrongObject | syntax | badEncoding | encodingUnsupported | cannotCast | nonBoolean | booleanInput | unsupported
  deriving Repr, BEq, DecidableEq

def PgFormError.sqlstate : PgFormError → Option String
  | .badEncoding => some "22023" | .encodingUnsupported => some "0A000"
  | .syntax => some "42601" | .cannotCast => some "42846"
  | .wrongObject => some "42809" | .undefined => some "42883" | .wrongType | .nonBoolean => some "42804" | .booleanInput => some "22P02" | .unsupported => none

def pgStringLiteral : Advanced.Expr → Option String
  | .literal (.text s) => some s | _ => none

def pgColumnName : Advanced.Expr → Option Name
  | .column _ name _ => some name | _ => none

private def xmlLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- Sufficient XML grammar for unknown literals. A single root, balanced ASCII
    element names, printable text, and empty elements validate under either
    PostgreSQL xmloption setting. Other attributes, entities and declarations require
    a more general XML derivation. -/
private def scanXmlDocument : Nat → List Char → List String → Bool → Bool
  | 0,_,_,_ => false
  | _ + 1,[],stack,root => root && stack.isEmpty
  | fuel + 1,'<' :: '/' :: input,tag :: rest,root =>
    let (name,tail) := input.span (fun c => xmlLetter c || c.isDigit)
    match tail with
    | '>' :: tail => String.ofList name == tag && scanXmlDocument fuel tail rest root
    | _ => false
  | fuel + 1,'<' :: first :: input,stack,root =>
    if !xmlLetter first || (stack.isEmpty && root) then false else
      let (name,tail) := input.span (fun c => xmlLetter c || c.isDigit)
      let tail := if " xmlns=\"".toList.isPrefixOf tail then
        let (uri,endTag) := (tail.drop 8).span (fun c => xmlLetter c || c.isDigit || ":/.-_".toList.contains c)
        let u := String.ofList uri
        let host := (u.drop 7).toString.toList
        if u.startsWith "http://" && !host.isEmpty && host.all (fun c => xmlLetter c || c.isDigit || c == '.') then
          match endTag with | '"' :: remaining => remaining | _ => tail
        else tail
        else tail
      match tail with
      | '/' :: '>' :: tail => scanXmlDocument fuel tail stack true
      | '>' :: tail => scanXmlDocument fuel tail (String.ofList (first::name) :: stack) true
      | _ => false
  | fuel + 1,c :: input,stack,root =>
    let space := [' ', '\t', '\n', '\r'].contains c
    (space || (!stack.isEmpty && 32 ≤ c.toNat && c.toNat ≤ 126 && c != '&' && c != '<')) &&
      scanXmlDocument fuel input stack root

def simpleXmlDocument (s : String) : Bool :=
  !s.contains "]]>" && scanXmlDocument (s.length + 1) s.toList [] false

private def stockBoolean (raw : String) :=
  let s := raw.trimAscii.toString.toLower
  !s.isEmpty && (["true","false","yes","no"].any (·.startsWith s) || ["0","1","on","of","off"].contains s)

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

private def checkedUnknowns (args : List ScalarInput) (texts : List (Option String)) (targets : List ScalarType) : Bool :=
  (args.zip (texts.zip targets)).all fun (a,text,t) =>
    match a with
    | .known _ | .unknown true => true
    | .unknown false =>
      t.isString || (text.any fun s => t.numericRank.isSome && s.toInt?.any (fun n => n.natAbs ≤ 32767))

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
  if let .bitLiteral hex digits := form then
    let allowed := if hex then "0123456789abcdefABCDEF" else "01"
    unless digits.toList.all allowed.toList.contains do throw .unsupported
    return ⟨[],⟨.bit [],false⟩⟩
  if form == .collationFor then
    let [arg] := args | throw .unsupported
    let some t := arg.base | throw .unsupported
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
    | [.unknown false],[some text] => unless stockBoolean text do throw .booleanInput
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
