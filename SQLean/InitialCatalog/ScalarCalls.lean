import SQLean.InitialCatalog.CheckedCalls

/-! Single-expression calls in the unmodified pg_catalog. Distinguish
an unknown string from a typed value through candidate selection, then
apply the selected input function. This describes parse analysis only.
In particular cstring consumers and replication routines are never run. -/
namespace SQLean.InitialCatalog.ScalarCalls
open Advanced SelectContract

private inductive Input where
  | typed (ty : ScalarType)
  | unknown (text : Option String)
  deriving BEq, Repr

private def argument (e : Advanced.Expr) : Option Input := do
  match e with
  | .null => return .unknown none
  | .cast .null ⟨.name,[]⟩ => return .typed .name
  | .literal (.text s) => return .unknown (some s)
  | .cast .null ⟨.named ns n,[]⟩ =>
    guard (ns.all (· == "pg_catalog"))
    if n == "bpchar" then return .typed (.char [])
    if n == "oid" then return .typed (.catalogAtom .oid)
  | .call path [.literal (.int x),.literal (.int y)] =>
    guard (builtinName path == some "point" && x ≤ 2147483647 && y ≤ 2147483647)
    return .typed (.catalogAtom .point)
  | .literal _ | .decimal _ | .cast .null _ | .cast (.literal _) _
  | .unary .neg (.literal (.int _)) => pure ()
  | .array es =>
    guard (!es.isEmpty && es.all fun a => a matches .literal _ | .cast (.literal _) _)
  | _ => none
  let a ← (checkCompleteExpr 256 .basicV37 [] .empty e).toOption
  guard (a.uses.isEmpty && (a.derivation == .none || a.derivation == .implicit .databaseDefault))
  let t ← a.type
  return .typed t.base.unmodified

-- Only use negative overload information for these closed families.
private def covered : ScalarType → Bool
  | .int32 | .smallInt | .int64 | .numeric [] | .doublePrecision | .real | .bool
  | .text | .char [] | .varchar [] | .name | .json | .jsonb | .array _ => true
  | .catalogAtom a => (a matches .internalChar | .oid | .xid8 | .regtype | .inet | .macaddr
      | .macaddr8 | .money | .pgLsn | .int2vector | .oidvector | .point | .box | .circle | .polygon)
  | _ => false

private def textInput : ScalarType → Bool
  | .text | .char [] | .varchar [] | .name | .catalogAtom .internalChar => true
  | _ => false

private def compatible (input : Input) (target : ScalarType) : Bool :=
  match input with
  | .unknown _ => true
  | .typed t => t == target || match target with
    | .text => textInput t
    | .doublePrecision => (t matches .smallInt | .int32 | .int64 | .real | .numeric [])
    | .int32 => t == .smallInt
    | .catalogAtom .oid => (t matches .smallInt | .int32 | .int64 | .catalogAtom .regtype)
    | _ => false

private def convert (input : Input) (target : ScalarType) : Option (Option String) := do
  let .unknown (some s) := input | return none
  match target with
  | .text => return none
  | .catalogAtom .point | .catalogAtom .polygon =>
    if target == .catalogAtom .point && pointLiteral s then return none
    if target == .catalogAtom .point then
      if let .refused "22003" := LiteralInput.classify .doublePrecision s then
        return some "22003"
    -- Point input may reject its first coordinate for overflow before
    -- looking for a comma. Admit only short ordinary non-exponents.
    guard (!s.contains ',' && s.utf8ByteSize < 64 && !s.toLower.contains 'e' &&
      !s.toLower.contains 'p')
    return some "22P02"
  | .catalogAtom .oid =>
    if s == "0" || (!s.startsWith "0" && s.toNat?.any (· ≤ 4294967295)) then return none
    guard (s.isEmpty || s.startsWith "{" || s.toList.head?.any Char.isAlpha ||
      (s.contains '.' && s.toList.all fun c => c == '.' || c.isDigit))
    return some "22P02"
  | _ =>
    match LiteralInput.classify target s with
    | .accepted => return none
    | .refused code => return some code
    | _ => none

abbrev Decision := Except String ScalarType

/-- Filter all known types before converting unknown literals. An absent
overload takes priority over a bad literal in a different argument. -/
private def exact (args : List Input) (params : List ScalarType) (result : ScalarType) :
    Option Decision := do
  guard (args.length == params.length)
  if !(args.zip params).all (fun (x,t) => compatible x t) then return .error "42883"
  for (x,t) in args.zip params do
    if let some code ← convert x t then return .error code
  return .ok result

private def isArray : ScalarType → Bool
  | .array _ | .catalogAtom .int2vector | .catalogAtom .oidvector => true
  | _ => false

private def resolve (name : Name) (args : List Input) : Option Decision := do
  guard (args.all fun | .typed t => covered t | _ => true)
  match name,args with
  | "format_type",[_] => return .error "42883"
  | "array_to_json",[.typed t] | "hash_array",[.typed t] =>
    if !isArray t then return .error "42883"
    return .ok (if name == "hash_array" then .int32 else .json)
  | "unnest",[.typed t] =>
    guard (!isArray t)
    return .error "42883"
  | "array_in",[a,b,c] | "anyrange_in",[a,b,c] =>
    -- The first argument is cstring. No implicit pg_cast edge from
    -- a concrete type in the admitted population has that target.
    if let .typed _ := a then return .error "42883"
    exact [b,c] [.catalogAtom .oid,.int32]
      (.catalogAtom (if name == "array_in" then .anyarray else .anyrange))
  | "point",[_,_] => exact args [.doublePrecision,.doublePrecision] (.catalogAtom .point)
  | "circle",[_,_] => exact args [.catalogAtom .point,.doublePrecision] (.catalogAtom .circle)
  | "box",[_,_] => exact args [.catalogAtom .point,.catalogAtom .point] (.catalogAtom .box)
  | "polygon",[.unknown _] => exact args [.catalogAtom .polygon] (.catalogAtom .polygon)
  | "polygon",[.typed t] =>
    -- The one-argument type-name spelling can select an I/O cast
    -- from a typed string. Only unknown constants are decoded now.
    if t == .catalogAtom .internalChar then none
    else if textInput t || (t matches .catalogAtom .polygon | .catalogAtom .box | .catalogAtom .circle)
      then return .ok (.catalogAtom .polygon)
      else return .error "42883"
  | "cotd",[_] => exact args [.doublePrecision] .doublePrecision
  | "parse_ident",.typed .name :: _ => none -- C collation requires a separate derivation
  | "parse_ident",[_] => exact args [.text] (.array .text)
  | "parse_ident",[_,_] => exact args [.text,.bool] (.array .text)
  | "pg_replication_origin_create",[_] => exact args [.text] (.catalogAtom .oid)
  | "xpath",[_,.typed _] => exact args [.text,.catalogAtom .xml] (.array (.catalogAtom .xml))
  | "width_bucket",[.typed t,.typed (.array .int32)] =>
    if t == .catalogAtom .oid || t == .catalogAtom .regtype then return .ok .int32
    guard (t matches .bool | .name | .char [] | .varchar [] | .json | .jsonb | .array _
      | .catalogAtom .xid8 | .catalogAtom .point | .catalogAtom .box | .catalogAtom .polygon | .catalogAtom .circle)
    return .error "42883"
  | _,_ => none

private def application : Advanced.Expr → Option (Name × List Advanced.Expr)
  | .call path es => do return (← builtinName path,es)
  | .namedCall path args => do
    guard (builtinName path == some "parse_ident")
    let es ← match args with
      | [.named "str" s _] => some [s]
      | [.positional s,.named "strict" b _] | [.named "str" s _,.named "strict" b _]
      | [.named "strict" b _,.named "str" s _] => some [s,b]
      | _ => none
    return ("parse_ident",es)
  | _ => none

private def extract (q : Advanced.Query) : Option (Name × Name × List Input) := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items}})
  let [.expression e alias] := s.items | none
  guard (alias.all TableNamespace.idOK)
  let (name,es) ← application e
  return (name,alias.getD name,← es.mapM argument)

structure Proof (q : Advanced.Query) where
  name : Name
  label : Name
  args : List Input
  shape : extract q = some (name,label,args)
  result : Decision
  resolution : resolve name args = some result

def check? (q : Advanced.Query) : Option (Proof q) := do
  match h : extract q with
  | none => none
  | some (n,label,args) =>
    match r : resolve n args with
    | none => none
    | some result => return ⟨n,label,args,h,result,r⟩

def Proof.decision (p : Proof q) : Except String (List OutputColumn) := do
  let t ← p.result
  return [⟨p.label,⟨t,true⟩,t.defaultCollation⟩]

def profileName := "sqlean-pg16-initial-scalar-call-v0.1"

end SQLean.InitialCatalog.ScalarCalls
