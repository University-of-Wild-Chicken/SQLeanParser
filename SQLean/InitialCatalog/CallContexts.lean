import SQLean.InitialCatalog.DescribedLiterals
import SQLean.InitialCatalog.Functions
import SQLean.SetReturningContract.Checker

/-! Further parse-analysis rules for the stock 16.15 catalogs.

These derivations are local to the initial environment. A supplied schema
cannot inherit closed-world missing-name facts, pg_catalog overloads or
xmloption. Child expressions must first transform in the certified source
namespace. Execution of even a well-typed expression may still fail. -/
namespace SQLean.InitialCatalog.CallContexts
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-call-contexts-v0.1"

def conditions := [
  "The stock PostgreSQL 16.15 function and operator signatures are visible, including information_schema. UTF8, XML support and xmloption=CONTENT are in effect.",
  "The contract covers Parse and Describe. It does not execute any function, inspect the SQL text passed to query_to_xml or require an equality operator for JSON array elements at runtime."]

private abbrev Answer := Except String ExactType
private def yes (t : ScalarType) (nullable := true) : Answer := .ok ⟨t,nullable⟩

private def typed (e : Advanced.Expr) (scope : SelectContract.Scope := .empty) : Option ExactType := do
  let c ← (checkCompleteExpr 256 .basicV37 [] scope e).toOption
  guard (c.uses.isEmpty && (c.derivation == .none || c.derivation == .implicit .databaseDefault))
  c.type

private def plain (q : Advanced.Query) : Option Advanced.Select := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty && q.locking.isEmpty &&
    q.limit.isNone && q.offset.isNone && s.distinctOn.isEmpty && s.groupBy.isEmpty && s.having.isNone)
  return s

private def standalone (e : Advanced.Expr) : Advanced.Query :=
  { body := .select {items := [.expression e]} }

private def stock (e : Advanced.Expr) (oid : Nat) : Bool := Id.run do
  let some result := Functions.check? (standalone e) | return false
  return result.result.oid == oid && !result.result.returnsSet

private def textArgument (e : Advanced.Expr) : Bool :=
  (e matches .literal (.text _) | .null) || (typed e).any (·.base == .text)

private def unknown : Advanced.Expr → Bool
  | .literal (.text _) | .null => true
  | _ => false

/-- In the restricted domain each of int4, int8 and numeric is an overload
of gcd and lcm. An all-int2 or all-unknown pair has no exact position and
there is no preferred candidate. Otherwise the widest explicit type wins. -/
private def commonInteger (a b : Advanced.Expr) : Option Answer := do
  if unknown a && unknown b then return .error "42725"
  let x ← typed a
  let y ← typed b
  let types := [x.base,y.base]
  guard (types.all fun t => [.smallInt,.int32,.int64].contains t)
  if types.contains .int64 then return yes .int64 (x.nullable || y.nullable)
  if types.contains .int32 then return yes .int32 (x.nullable || y.nullable)
  return .error "42725"

/-- The second argument is considered before regclass input is decoded.
A boolean does not implicitly convert to text. A numeric OID need not
identify a relation until the function is actually invoked. -/
private def relationSize (s : String) (tail : List Advanced.Expr) : Option Answer := do
  match tail with
  | [.literal (.bool _)] => return .error "42883"
  | [t] => guard (textArgument t)
  | [] => pure ()
  | _ => none
  let name := match s.splitOn "." with
    | [n] | ["pg_catalog",n] => n
    | _ => ""
  let decimal := !s.isEmpty && s.length ≤ 9 && !s.startsWith "0" && s.toList.all Char.isDigit
  guard (decimal || relationNames.contains name)
  return yes .int64

/-- oidin reads a short hexadecimal spelling in base zero before
checking the OID's unsigned 32-bit range. -/
private def hexOid (s : String) : Option Answer := do
  guard (s.toLower.startsWith "0x" && s.length ≤ 11)
  let ds := (s.drop 2).toString
  if ds.isEmpty || ds.startsWith "-" then return .error "22P02"
  guard (ds.toLower.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
  if ds.length == 9 && !ds.startsWith "0" then return .error "22003"
  return yes .bool

private def xmlText : Advanced.Expr → Bool
  | .cast e ⟨.text,[]⟩ => stock e 2924
  | _ => false

private def call (path : List Name) (args : List Advanced.Expr) : Option Answer := do
  let name ← builtinName path
  match name,args with
  | "gcd",[a,b] | "lcm",[a,b] => commonInteger a b
  | "array_to_string",a :: ts =>
    guard (unknown a && (ts.length == 1 || ts.length == 2) && ts.all textArgument)
    return .error "42804"
  | "lag",[a] | "lead",[a] =>
    guard (unknown a || (typed a).isSome)
    return .error "42809"
  | "pg_relation_size",.literal (.text s) :: tail => relationSize s tail
  | "amvalidate",[.literal (.text s)] => hexOid s
  | "md5",[a] | "length",[a] =>
    guard (xmlText a)
    return yes (if name == "md5" then .text else .int32)
  | _,[a,.cast (.cast (.literal (.text raw)) ⟨.int,[]⟩) ⟨.text,[]⟩] =>
    -- Function arguments are transformed from left to right before lookup.
    guard (xmlText a)
    let .refused state := LiteralInput.classify .int32 raw | none
    return .error state
  | _,_ => none

private def schemaTest : Nat → Advanced.Expr → Bool
  | 0,_ => false
  | _+1,.isNull (.call path [arg]) _ =>
    (builtinName path).any (fun n => n == "to_regclass" || n == "to_regprocedure") && textArgument arg
  | fuel+1,.binary op a b =>
    (op == .and || op == .or) && schemaTest fuel a && schemaTest fuel b
  | _+1,_ => false

private def notify : Advanced.Expr → Bool
  | .call path [a,b] => builtinName path == some "pg_notify" && textArgument a && textArgument b
  | _ => false

/-- Explicit collations on distinct function arguments need not agree
until assign_query_collations. Operator lookup happens earlier, and
there is no equality operator on the two results of type void. -/
private def voidOperand : Advanced.Expr → Bool
  | .call path [a,b] =>
    builtinName path == some "pg_notify" && [a,b].all fun x =>
      match x with
      | .collate (.cast (.literal (.text _)) ⟨.text,[]⟩) [n] => ["C","POSIX","default"].contains n
      | _ => textArgument x
  | _ => false

private def ops (op : ExpressionOperator) (unary : Bool) (args : List Advanced.Expr) :
    Option Answer := do
  guard (args.length == (if unary then 1 else 2))
  if unary && ["?|","?-"].contains op.symbol &&
      (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"]) then
    if let [a] := args then
      if let some arg := DescribedLiterals.item (.expression a) then
        -- isvertical and ishorizontal have both lseg and line inputs.
        if [601,628].contains arg.typeOid then return yes .bool
  guard (args.all (fun e => unknown e || (typed e).isSome))
  if let [ns] := op.qualifiers then
    guard (TableNamespace.idOK ns)
    if unknownSchema ns then return .error "3F000"
  guard (op.qualifiers.isEmpty || op.qualifiers == ["pg_catalog"])
  match op.symbol,args with
  | "&&",[_] | "<@",[_] | "?&",[_] | "->",[_] =>
    -- These stock operators have no prefix entry.
    return .error "42883"
  | "?|",[a] | "?-",[a] =>
    -- The two prefix signatures take lseg and line.
    guard ((typed a).any fun x => x.base.isArray)
    return .error "42883"
  | "?-",[a,_] | "?||",[a,_] =>
    guard ((typed a).any (·.base == .jsonb))
    return .error "42883"
  | "|",[a,b] =>
    guard (unknown a && unknown b)
    return .error "42725"
  | "!~~",[a,b] | "~~",[a,b] =>
    guard (unknown a && unknown b)
    return yes .bool (a == .null || b == .null)
  | _,_ => none

private def simpleName (s : String) :=
  !s.isEmpty && s.toList.all (fun c => c.isAlpha || c == '_' || c == ':')

/-- No DTD or entity declarations occur in the accepted shapes below.
Adjacent attributes with the same lexical name violate XML uniqueness.
Replacing an incorrect final close name must yield a complete document. -/
private def malformed (s : String) : Bool := Id.run do
  unless s.startsWith "<" && s.utf8ByteSize < 4096 && !s.contains "<!" && !s.contains "<?" do return false
  if simpleName (s.drop 1).toString then return true
  if s.endsWith "/>" then
    let [tag,a,b] := ((s.drop 1).dropEnd 2).toString.splitOn " " | return false
    let [k,v] := a.splitOn "=" | return false
    let [j,w] := b.splitOn "=" | return false
    return simpleName tag && k == j && simpleName k && [v,w].all (fun t =>
      t.startsWith "\"" && t.endsWith "\"" && t.length ≥ 2 && ((t.drop 1).dropEnd 1).toString.toList.all Char.isAlpha)
  let [left,right] := s.splitOn "</" | return false
  unless right.endsWith ">" do return false
  let finish := (right.dropEnd 1).toString
  let some start := ((left.drop 1).toString.splitOn ">").head?.bind (fun x => (x.splitOn " ").head?) | return false
  unless simpleName start && simpleName finish do return false
  if start != finish then return simpleXmlDocument (left ++ "</" ++ start ++ ">")
  let [tag,ref] := left.splitOn ">&" | return false
  let entity := (ref.dropEnd 1).toString
  return tag == "<" ++ start && ref.endsWith ";" && simpleName entity &&
    !["amp","lt","gt","apos","quot"].contains entity

/-- Empty element with one or more namespace declarations. Each
declaration must bind a distinct unreserved ASCII prefix to a simple
absolute URN. Exclude entities, quoted delimiters and data children. -/
private def namespaceElement (s : String) : Bool := Id.run do
  unless s.utf8ByteSize ≤ 4096 && s.startsWith "<" && s.endsWith "/>" do return false
  let tag :: attrs := ((s.drop 1).dropEnd 2).toString.splitOn " " | return false
  let word := fun (x : String) => !x.isEmpty && x.toList.all Char.isAlpha
  unless word tag && !attrs.isEmpty do return false
  let mut seen := []
  for attr in attrs do
    let [key,v] := attr.splitOn "=" | return false
    let ["xmlns",k] := key.splitOn ":" | return false
    unless word k && !(k.toLower.startsWith "xml") && !seen.contains k &&
      v.startsWith "\"urn:" && v.endsWith "\"" && word ((v.drop 5).dropEnd 1).toString do return false
    seen := k :: seen
  return true

private def document (s : String) : Option Answer := do
  if malformed s then return .error "2200N"
  guard (simpleXmlContent s || namespaceElement s)
  return yes .bool false

/-- array_eq(anyarray, anyarray) is available at analysis time. The
element's own equality function is sought at execution. In contrast
DISTINCT obtains a grouping operator while transforming the query. -/
private def jsonArray (e : Advanced.Expr) : Option ExactType := do
  let t ← typed e
  guard (t.base == .array .json)
  return t

private def arrayComparison (lhs rhs : List Advanced.Expr) : Option Answer := do
  guard (lhs.length == rhs.length && !lhs.isEmpty && lhs.length ≤ 1600)
  let xs ← lhs.mapM fun e => typed e
  let ys ← rhs.mapM fun e => typed e
  guard (xs.any (·.base == .array .json) && (xs.zip ys).all fun (a,b) =>
    a.base == b.base && [.int32,.int64,.bool,.array .json].contains a.base)
  return yes .bool ((xs ++ ys).any (·.nullable))

/-- A successful pairwise comparison has typed every field on both
sides. The selected identities agree at each position, even when the
array operator delays checking the element type. -/
private theorem comparison_fields {lhs rhs : List Advanced.Expr} {result : ExactType}
    (h : arrayComparison lhs rhs = some (.ok result)) :
    ∃ xs ys : List ExactType,
      lhs.mapM (fun e => typed e) = some xs ∧ rhs.mapM (fun e => typed e) = some ys ∧
      (∀ a b, (a,b) ∈ xs.zip ys → a.base == b.base) ∧
      result.base = .bool ∧ result.nullable = (xs ++ ys).any (·.nullable) := by
  unfold arrayComparison at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Pure.pure, yes] at h
  obtain ⟨_,_,xs,hx,ys,hy,_,ok,eq⟩ := h
  simp at eq
  subst result
  refine ⟨xs,ys,hx,hy,?_,rfl,by simp⟩
  intro a b mem
  unfold guard at ok
  split at ok
  · rename_i premise
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp premise).2 _ mem)).1
  · contradiction

private def projected (e : Advanced.Expr) : Option Answer := do
  if schemaTest 32 e then return yes .bool false
  match e with
  | .call path args => call path args
  | .pgScalar (.document _) [.literal (.text s)] => document s
  | .pgScalar (.operatorCall op unary) args => ops op unary args
  | .pgScalar .complement [a] =>
    guard (unknown a)
    return .error "42725"
  | .binary .eq (.row xs) (.row ys) => arrayComparison xs ys
  | .binary op a b =>
    if voidOperand a && voidOperand b && [.eq,.ne].contains op then return .error "42883"
    guard (op == .eq)
    if (a matches .call _ []) && stock a 2854 && (typed b).any (·.base == .int32) then
      return yes .bool (← typed b).nullable
    let x ← typed a
    let y ← typed b
    let incompatible := fun (u v : ScalarType) =>
      u == .array .json && [.array .int32,.array .int64,.array .bool].contains v
    if incompatible x.base y.base || incompatible y.base x.base then return .error "42883"
    arrayComparison [a] [b]
  | .array xs =>
    guard (!xs.isEmpty && xs.all notify)
    return .error "42704"
  | .inQuery x child =>
    let left ← jsonArray x
    let cert ← (SelectContract.checkQuery .basicV37 [] [] child).toOption
    let [right] := cert.output | none
    guard (right.type.base == left.base)
    return yes .bool (left.nullable || right.type.nullable)
  | _ => none

private def duplicate (args : List Advanced.CallArgument) : Bool :=
  let keys := args.filterMap (·.name?)
  keys.eraseDups.length != keys.length

private def argumentOK (scope : SelectContract.Scope) (arg : Advanced.Expr) : Bool :=
  match arg with
  | .parameter (.numbered i) => 1 ≤ i && i ≤ 100
  | _ => unknown arg || (typed arg scope).isSome

/-- Names are checked after the actual argument expressions and before
routine lookup. The stock left/right and lower/upper overloads have no
named parameters. We exclude the composite-field shorthand. -/
private def named (scope : SelectContract.Scope) (path : List Name)
    (args : List Advanced.CallArgument) : Option Answer := do
  let es := args.map (·.expression)
  guard (path.all TableNamespace.idOK && args.length ≤ 100 &&
    args.any (·.name?.isSome) && args.all (fun a => a.name?.all TableNamespace.idOK))
  for arg in es do
    if let .cast (.literal (.text raw)) ⟨.int,[]⟩ := arg then
      if let .refused state := LiteralInput.classify .int32 raw then return .error state
    if let .column none n none := arg then
      if TableNamespace.idOK n && (scope.matchingRelations n).isEmpty && !scope.output.any (·.name == n) then
        return .error "42703"
    guard (argumentOK scope arg)
  if duplicate args then return .error "42601"
  let keys := args.filterMap (·.name?)
  guard ((args.take (args.length - keys.length)).all (·.name?.isNone) &&
    es.all fun e => unknown e || (typed e scope).any (fun t => [.int32,.text,.bool,.int64].contains t.base))
  if (builtinName path).any (fun n => ["left","right","lower","upper"].contains n) then
    return .error "42883"
  let some (.noRoutine _) := QueryLookup.callFailure path es true | none
  return .error "42883"

private def sourced (fromClause : Option Advanced.From) (e : Advanced.Expr) : Option Answer := do
  if let some src := fromClause then
    let .derived ⟨.values _,[],false,[],none,none,[],false⟩ _ _ false := src | none
  let src ← (checkSource 256 .basicV37 [] [] [] fromClause).toOption
  guard src.uses.isEmpty
  match e with
  | .namedCall path args => named src.scope path args
  | .call path [x] =>
    let fn ← builtinName path
    guard (fromClause.isSome && ["to_jsonb","to_json"].contains fn && (x matches .column ..))
    let a ← typed x src.scope
    guard ([.int32,.int64,.text,.bool,.json,.jsonb].contains a.base)
    return yes (if fn == "to_jsonb" then .jsonb else .json) a.nullable
  | _ => none

/-- Bind the child source before rejecting an absent zero-argument
window routine. The child's first target fails before any outer target
or any subsequent window definition is transformed. -/
private def absentWindow (child : Advanced.Query) : Option Answer := do
  let s ← plain child
  let .expression (.pgScalar (.appliedWindow (.inline _)) (.call path [] :: _)) _ :: _ := s.items | none
  let src ← (checkSource 256 .basicV37 [] [] [] s.source).toOption
  guard src.uses.isEmpty
  let some (.noRoutine _) := QueryLookup.callFailure path [] false | none
  return .error "42883"

private def expandField (child : Advanced.Query) (alias : Name) (e : Advanced.Expr) : Option Answer := do
  let s ← plain child
  guard (s.source.isNone && !s.distinct && s.whereClause.isNone)
  let [.expression (.call ["information_schema","_pg_expandarray"] [x]) (some field)] := s.items | none
  let .fieldSelect (.column ns name none) selected := e | none
  guard (TableNamespace.idOK field && TableNamespace.idOK selected && ns.all (· == alias) && name == field)
  let arg ← typed x
  let .array t := arg.base | none
  guard ([.int32,.int64,.text,.bool].contains t)
  -- transformIndirection can also interpret a non-field name as a routine
  -- on the complete row. The other stock overloads remain outside.
  match selected with
  | "x" => return yes t
  | "n" => return yes .int32
  | "to_json" => return yes .json
  | "to_jsonb" => return yes .jsonb
  | _ =>
    guard (!routineNames.contains selected && !catalogNames.contains selected)
    return .error "42703"

private def whereSet (items : List Advanced.SelectItem) (predicate : Advanced.Expr) : Option Answer := do
  let .call path [x] := predicate | none
  guard (builtinName path == some "unnest")
  let result ← (SetReturningContract.checkItems .basicV37 [] [] [] .empty 256 items).toOption
  guard (result.uses.isEmpty && result.output.length ≤ 1664)
  let arg ← typed x
  if arg.base == .int32 then return .error "42883"
  let .array t := arg.base | none
  guard ([.int32,.int64,.text,.bool].contains t)
  return .error "0A000"

private def infer (s : Advanced.Select) (e : Advanced.Expr) : Option Answer := do
  if let some (.derived child alias [] false) := s.source then
    guard (TableNamespace.idOK alias)
    if let some failure := absentWindow child then return failure
    if !s.distinct then
      if let some result := expandField child alias e then
        if s.whereClause.isNone then return result
        -- Target transformation precedes WHERE. No other field is
        -- visible in this derived table except the record itself.
        if let .error _ := result then return result
        let some (.column ns name none) := s.whereClause | none
        let .select inner := child.body | none
        let [.expression _ (some field)] := inner.items | none
        guard (TableNamespace.idOK name && name != field && name != alias && ns.all (· == alias) &&
          !routineNames.contains name && !catalogNames.contains name)
        return .error "42703"
  if let some predicate := s.whereClause then
    guard s.source.isNone
    return ← whereSet s.items predicate
  if s.distinct then
    guard (s.source.isNone && (jsonArray e).isSome)
    return .error "42883"
  if s.source.isSome || (e matches .namedCall ..) then return ← sourced s.source e
  projected e

def evaluate (q : Advanced.Query) : Option (Except String (List OutputColumn)) := do
  let s ← plain q
  let [.expression e alias] := s.items | none
  guard (alias.all TableNamespace.idOK)
  match ← infer s e with
  | .error state => return .error state
  | .ok t => return .ok [⟨outputName e alias,t,t.base.defaultCollation⟩]

/-- A positive decision is a singleton projection preserving the SQL
alias. An error path cannot issue a result descriptor. -/
theorem singleton {q : Advanced.Query} {cols : List OutputColumn}
    (h : evaluate q = some (.ok cols)) : cols.length = 1 := by
  unfold evaluate at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Pure.pure] at h
  obtain ⟨s,_,h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h <;> simp at h
    subst cols
    rfl
  · contradiction

structure Certificate (q : Advanced.Query) where
  result : Except String (List OutputColumn)
  derived : evaluate q = some result

def check? (q : Advanced.Query) : Option (Certificate q) :=
  match h : evaluate q with
  | none => none
  | some result => some ⟨result,h⟩

end SQLean.InitialCatalog.CallContexts
