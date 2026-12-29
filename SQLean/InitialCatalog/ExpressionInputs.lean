import SQLean.InitialCatalog.DescribedLiterals
import SQLean.InitialCatalog.Collations
import SQLean.InitialCatalog.Recursive
import SQLean.InitialCatalog.ScalarCalls
import SQLean.InitialCatalog.ScalarOperators
import SQLean.InitialCatalog.GroupedInputs
import SQLean.SelectContract.StockCallLookup
import SQLean.SuppliedBoundary

/-! First-error and descriptor judgments for closed PostgreSQL query inputs.
A row expression can supply a field without a function. A CTE can supply a
range variable without installing a regclass. Neither changes pg_proc. -/
namespace SQLean.InitialCatalog.ExpressionInputs
open Advanced SelectContract

abbrev Columns := List (String × Nat)
abbrev Result := Except String Columns

def conditions : List String := [
  "The anonymous row has PostgreSQL's default field names. No extension supplies additional casts, routines or array handlers.",
  "Statement analysis starts with no temporary namespace, no user-defined collations and no preceding statements in the transaction."]

private def stock (path : List Name) (n : Name) :=
  path == [n] || path == ["pg_catalog",n]

private def int4 : Advanced.Expr → Bool
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

private def valueOid : Advanced.Expr → Option Nat
  | .literal (.bool _) => some 16
  | .literal (.int n) => if n ≤ 9223372036854775807 then some (if n ≤ 2147483647 then 23 else 20) else none
  | _ => none

/-- Only unqualified calls with one positional row argument can be
projections. ALL does not by itself request aggregate processing here.
Unknown string and NULL fields require separate record coercion rules. -/
def field? (e : Advanced.Expr) (label : Option Name) : Option Columns := do
  let (name,values) ← match e with
    | .call [n] [.row xs]
    | .pgScalar (.quantifiedCall .all [n] [none] []) [.row xs] => some (n,xs)
    | _ => none
  guard (values.length ≤ 1600 && label.all TableNamespace.idOK)
  let fields ← values.mapM valueOid
  let pos ← QueryLookup.rowField? name values
  return [(label.getD name, ← fields[pos]?)]

/-- The explicit array input header has signed int32 endpoints. Parse the
body independently and compare the mathematical width before allocating
anything. PostgreSQL requires room for upper + 1. -/
private def endpoint (s : String) : Option Int := do
  let digits := if s.startsWith "-" then (s.drop 1).toString else s
  guard (!digits.isEmpty && digits.length ≤ 10 && digits.toList.all Char.isDigit)
  (LiteralInput.integerValue s 32).toOption

structure Dimension where
  lower : Int
  upper : Int
  count : Nat
  admissible : lower ≤ upper ∧ upper < 2147483647
  width : upper - lower + 1 = Int.ofNat count

def boundedArray (s : String) : Option Dimension := do
  guard (s.startsWith "[" && s.endsWith "}" && s.length ≤ 8192)
  let [header,body] := ((s.drop 1).dropEnd 1).toString.splitOn "]={" | none
  let [a,b] := header.splitOn ":" | none
  let lo ← endpoint a
  let hi ← endpoint b
  let values := body.splitOn ","
  if admissible : lo ≤ hi ∧ hi < 2147483647 then
    if width : hi - lo + 1 = Int.ofNat values.length then
      guard (values.all (fun v => (endpoint v).isSome))
      return ⟨lo,hi,values.length,admissible,width⟩
  none

private def dims (e : Advanced.Expr) (label : Option Name) : Option Columns := do
  let .call path [.cast (.literal (.text raw)) ⟨.array .int,[]⟩] := e | none
  guard (stock path "array_dims")
  let _ ← boundedArray raw
  return [(label.getD "array_dims",25)]

private def missingCollation : Advanced.Expr → Option String
  | .collate (.literal (.text _)) [n] | .collate (.literal (.text _)) ["pg_catalog",n] => do
    guard (TableNamespace.idOK n && !collationNames.contains n)
    return "42704"
  | _ => none

private def intArray : Advanced.Expr → Bool
  | .array xs => !xs.isEmpty && xs.all int4
  | _ => false

private def textArray : Advanced.Expr → Bool
  | .array xs => !xs.isEmpty && xs.all (fun x => x matches .literal (.text _))
  | _ => false

private def rangeCall (e : Advanced.Expr) (name : Name) : Bool :=
  match e with
  | .call path [a,b] => stock path name && int4 a && int4 b
  | _ => false

/-- Analyze the inner operand before the enclosing routine. The stock
multirange(anyrange) accepts exactly one input. int4range has two- and
three-argument constructors and no cast from int8range. -/
private def incompatible (e : Advanced.Expr) : Bool :=
  match e with
  | .call path [arg] =>
    (stock path "cardinality" && int4 arg) ||
      (stock path "int4range" && rangeCall arg "int8range")
  | .call path [x,y] =>
    (stock path "cardinality" && intArray x && int4 y) ||
    (stock path "array_cat" && ((intArray x && textArray y) || (textArray x && intArray y))) ||
    (stock path "multirange" && rangeCall x "int4range" && rangeCall y "int4range")
  | _ => false

private def nestedFailure : Nat → Advanced.Expr → Option String
  | 0, _ => none
  | fuel+1, e => do
    if incompatible e then return "42883"
    match e with
    | .call path (arg :: _) =>
      guard (path.all TableNamespace.idOK && path.length ≤ 2)
      nestedFailure fuel arg
    | .caseExpr none ((.literal (.bool _),value) :: _) _ =>
      return (← QueryLookup.expression 128 value).code
    | .binary _ (.literal (.text _)) rhs => missingCollation rhs
    | _ => none

/-- A stock point requires a floating point coordinate after the opening
parenthesis. An alphabetic token cannot start one unless it can be a
non-finite literal accepted by float8in. -/
private def badCoordinate : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.named ns "point",[]⟩ =>
    ns.all (· == "pg_catalog") && match s.toLower.toList with
    | '(' :: c :: _ => c.isAlpha && c != 'i' && c != 'n'
    | _ => false
  | _ => false

/-- A canonical [lower,upper) integer range needs no successor arithmetic.
This admits signed ten-digit endpoints without extending that assumption
to inclusive upper or exclusive lower bounds. -/
private def halfOpen (s : String) : Bool := Id.run do
  unless s.startsWith "{[" && s.endsWith ")}" do return false
  let [lo,hi] := ((s.drop 2).dropEnd 2).toString.splitOn "," | return false
  let some a := endpoint lo | return false
  let some b := endpoint hi | return false
  return a ≤ b

private def argumentReady (e : Advanced.Expr) : Bool :=
  QueryLookup.bound e || (match e with
    | .array xs => !xs.isEmpty && xs.all intArray &&
        xs.all (fun x => match x,xs.head? with
          | .array ys,some (.array zs) => ys.length == zs.length
          | _,_ => false)
    | .cast .null ⟨.numeric,[precision,scale]⟩ =>
      0 < precision && precision ≤ 1000 && scale ≤ 1000
    | .cast (.literal (.text raw)) ⟨.named ns "int4multirange",[]⟩ =>
      ns.all (· == "pg_catalog") && (halfOpen raw ||
        (DescribedLiterals.item (.expression e none)).any (·.baseOid == 4451))
    | _ => false)

/-- The argument walk keeps declaration order. Never skip an unknown
operand in order to report an absent function or a notation error. -/
private def namedFailure (path : List Name) (args : List Advanced.CallArgument) : Option String := do
  guard (args.length ≤ 100 && path.length ≤ 2 && path.all TableNamespace.idOK)
  if !args.all (fun a => argumentReady a.expression) then
    let first ← args.find? (fun a => !argumentReady a.expression)
    return (← QueryLookup.expression 128 first.expression).code
  let mut names : List Name := []
  for arg in args do
    match arg.name? with
    | none => if !names.isEmpty then return "42601"
    | some name =>
      guard (TableNamespace.idOK name && !names.contains name)
      names := name :: names
  guard (!names.isEmpty)
  return (← QueryLookup.callFailure path (args.map Advanced.CallArgument.expression) true).code

private def scalar (s : Advanced.Select) : Option Result := do
  guard (s.source.isNone)
  let .expression e label :: _ := s.items | none
  guard (label.all TableNamespace.idOK)
  if let .namedCall path args := e then return .error (← namedFailure path args)
  if let .call path (arg :: _) := e then
    if path.all TableNamespace.idOK && badCoordinate arg then return .error "22P02"
  if let .call path [arg@(.cast _ ⟨.named _ "int4multirange",[]⟩)] := e then
    if argumentReady arg then return .error (← QueryLookup.callFailure path [arg] false).code
  -- The target list is transformed first, but DISTINCT grouping operators
  -- are requested only after WHERE has been analyzed.
  if let .array xs := e then
    guard (s.distinct && s.items.length == 1 && !xs.isEmpty && xs.all (fun x =>
      match x with
      | .cast (.literal (.text raw)) ⟨.json,[]⟩ => LiteralInput.classify .json raw == .accepted
      | _ => false))
    return .error (← QueryLookup.expression 128 (← s.whereClause)).code
  if let some code := nestedFailure 32 e then return .error code
  guard (s == {items := [.expression e label]})
  return .ok (← field? e label <|> dims e label)

private def fromRange (s : Advanced.Select) : Option Result := do
  match s.source with
  | some (.table n _ _ (some "pg_temp")) =>
    guard (TableNamespace.idOK n)
    return .error "42P01"
  | some (.rangeFunction (.namedCall path args) ..) =>
    return .error (← namedFailure path args)
  | some (.rangeFunction (.call path [.literal (.text raw)]) alias labels _ false) =>
    guard (stock path "int4" && alias.all TableNamespace.idOK && labels.length ≤ 1 &&
      labels.all TableNamespace.idOK && s == {items := [.all none none],source := s.source})
    match LiteralInput.classify .int32 raw with
    | .accepted => return .ok [(labels.head?.getD (alias.getD "int4"),23)]
    | .refused code => return .error code
    | _ => none
  | _ => none

/-- The anycompatiblearray input must share a category with the element
being appended. Get the input OIDs from a one-row VALUES binding. -/
private def valuePair (s : Advanced.Select) : Option String := do
  let some (.derived src name [left,right] false) := s.source | none
  let .values [[a,b]] := src.body | none
  guard (src == {body := .values [[a,b]]} && name != "" && TableNamespace.idOK name &&
    [left,right].all TableNamespace.idOK && left != right)
  let .expression e _ :: _ := s.items | none
  let .call path [.array [.column none l none], .column none r none] ←
    (match e with | .call _ [child@(.call ..)] => some child | _ => some e) | none
  guard (stock path "array_append" && l == left && r == right)
  let x ← valueOid a
  let y ← valueOid b
  guard ((x == 16) != (y == 16))
  return "42883"

private def cte (q : Advanced.Query) : Option String := do
  if let [c] := q.ctes then
    guard (c.options == {} && TableNamespace.idOK c.name)
    if !q.recursive then
      let .select a := c.query.body | none
      let [.expression e _] := a.items | none
      guard (int4 e && c.columns.length ≤ 1 && c.query == {body := .select {items := a.items}})
      let .select s := q.body | none
      let some (.rangeFunction (.call path [.literal (.text rel)]) ..) := s.source | none
      guard (stock path "pg_partition_tree")
      return (← QueryLookup.callFailure path [.literal (.text rel)] false).code
    let .set .union _ seed _ := c.query.body | none
    guard (c.query.ctes.isEmpty && seed.ctes.isEmpty)
    let .select s := seed.body | none
    let some (.derived v ..) := s.source | none
    guard v.ctes.isEmpty
    let .values ((x :: _) :: _) := v.body | none
    return ← missingCollation x
  let reordered ← Recursive.ordered? q
  let first :: _ := reordered.ctes | none
  let .values [[.call path []]] := first.query.body | none
  guard (first.query == {body := .values [[.call path []]]})
  return (← QueryLookup.callFailure path [] false).code

private def first (q : Advanced.Query) : Option Result := do
  guard (q.locking.isEmpty)
  if !q.ctes.isEmpty then return .error (← cte q)
  match q.body with
  | .values ((.pgScalar (.recordStar [n]) [] :: _) :: _) =>
    guard (TableNamespace.idOK n)
    return .error "42P01"
  | .select s =>
    if let some state := valuePair s then return .error state
    if let some failure := fromRange s then
      guard (q == {body := .select s})
      return failure
    guard (q == {body := .select s})
    scalar s
  | _ => none

private def wire : Except String (List OutputColumn) → Option Result
  | .ok cols => (GroupedInputs.descriptor? cols).map Except.ok
  | .error state => some (.error state)

private def empty := "{\"tables\":[]}"
private def noRoutines :=
  "{\"tables\":[],\"routineRegistry\":{\"definitions\":[],\"searchPath\":[\"public\"]}}"

/-- Check a previously established judgment in the same empty catalog.
The stock routine registry premise is only used for subscript endpoints
whose transformation needs an absence proof. -/
private def established (reason : String) (q : Advanced.Query) : Option Result := do
  match reason with
  | "distinct_on" | "unknown_string_context" =>
    let v ← QueryObligations.check? q
    guard (v.reason == reason)
    wire (v.result.mapError Prod.fst)
  | "recursive_dependency" =>
    let cert ← Recursive.check? q
    return .ok (← GroupedInputs.descriptor? cert.val)
  | "catalog_concatenation" => wire (← ScalarOperators.evaluate q)
  | "function_signature" => wire (← ScalarCalls.check? q).decision
  | "table_function_descriptor" =>
    let p ← StockCallLookup.project? empty q
    return .ok (← GroupedInputs.descriptor? [p.column])
  | "named_function_signature" | "table_function_call" | "array_element_operator" =>
    return .error (← QueryLookup.refute? q).code
  | "subscript_dimensions" =>
    let decision ← (SuppliedBoundary.check? noRoutines q).map (·.decision) <|>
      (SuppliedBoundary.check? empty q).map (·.decision)
    let .reject state := decision | none
    return .error state
  | _ => none

def evaluate (reason : String) (q : Advanced.Query) : Option Result :=
  established reason q <|> first q

end SQLean.InitialCatalog.ExpressionInputs
