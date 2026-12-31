import SQLean.SelectContract.CallBindings
import SQLean.InitialCatalog.Recursive
import SQLean.InitialCatalog.Xml

/-! Static analysis for PostgreSQL scalar forms that need an operand
context. A compact table inventory does not imply any extension or
application signatures. Each successful analysis states its premises.
A failed guard leaves the expression to the surrounding checker. -/
namespace SQLean.SelectContract.ScalarOperands
open Advanced
open Lean (Json toJson)

private def common := [
  "PostgreSQL 16.15, UTF8 database postgres, effective search path pg_catalog then public with stock input functions, casts, operators and collations. No competing overloads, temporary objects or intervening DDL. Analysis excludes execution, data, arithmetic errors and termination."]

private def extensions := [
  "Public has the indicated operator signatures from earthdistance 1.2, cube 1.5, hstore 1.8 and intarray 1.5. The two application prefix operators on bigint use pg_catalog.factorial."]

private def aggregates := [
  "The named public aggregates and their argument and result types agree with the reported signatures. Ordered inputs use stock btree ordering, including the text pattern operators."]

private def variadics := [
  "The public variadic functions vari(int4[]) returning void, myleast(anyarray) returning anyelement and formarray(anyelement,anyarray) returning anyarray are visible as indicated."]

private def creation := [
  "The named view and its row type are absent in public, the current role can create them, and there are no DDL hooks or other namespace conflicts. The displayed target columns describe a fresh view."]

structure Field where
  name : Name
  type : Name
  collation : Option String := none
  nullable : Bool := true
  deriving BEq, Repr

def Field.json (f : Field) := Json.mkObj [
  ("name",toJson f.name), ("type",toJson f.type), ("nullable",toJson f.nullable)]

private def column (n t : Name) : Field :=
  ⟨n,CallBindings.label t,if ["text","_text"].contains t then some "default" else none,true⟩

private def original (c : OutputColumn) : Option Field := do
  let name ← match c.type.base with
    | .int32 => some "int32"
    | .text => some "text"
    | .catalogAtom .xml => some "xml"
    | .char [n] => some ("char(" ++ toString n ++ ")")
    | _ => none
  return ⟨c.name,name,c.collation.map CollationId.label,c.type.nullable⟩

structure Plan where
  rule : String
  fields : List Field
  premises : List String := []
  issue : Option String := none
  view : Option Name := none
  details : List Json := []

def Plan.conditions (p : Plan) : List String :=
  common ++ p.premises ++ if p.view.isSome then creation else []

def Plan.columns (p : Plan) : List Json :=
  if p.view.isSome then [] else p.fields.map Field.json

def Plan.collations (p : Plan) : List (Option String) :=
  if p.view.isSome then [] else p.fields.map Field.collation

def Plan.json (p : Plan) := Json.mkObj [
  ("rule",toJson p.rule), ("view",toJson p.view), ("sqlstate",toJson p.issue),
  ("fields",toJson (p.fields.map Field.json)),
  ("collations",toJson (p.fields.map Field.collation)), ("bindings",toJson p.details)]

private def scalar (rule name ty : Name) (premises : List String := [])
    (details : List Json := []) : Plan :=
  {rule,fields := [column name ty],premises,details}

private def intVector (s : String) : Bool := Id.run do
  unless s.startsWith "{" && s.endsWith "}" && s.length ≤ 8192 do return false
  let raw := ((s.drop 1).dropEnd 1).toString
  if raw.isEmpty then return true
  return (raw.splitOn ",").all fun token => Id.run do
    let some n := token.trimAscii.toString.toInt? | return false
    return -2147483648 ≤ n && n ≤ 2147483647

private def vector : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.array .int,[]⟩ => intVector s
  | _ => false

private def point : Advanced.Expr → Bool
  | .cast (.literal (.text s)) ⟨.named ns "point",[]⟩ =>
    ns.all (· == "pg_catalog") && CallBindings.point? s == some 2
  | _ => false

/-- `pg_operator` projection including the binary and prefix entries
with the same spelling. A unary operand has no implicit left type. -/
abbrev Operator := Name × List Name × Name

def operators : List Operator := [
  ("!=-",["int8"],"numeric"),
  ("#",["_int4"],"int4"),
  ("#",["_int4","int4"],"int4"),
  ("%#",["hstore"],"_text"),
  ("%%",["hstore"],"_text"),
  ("&",["_int4","_int4"],"_int4"),
  ("<@>",["point","point"],"float8"),
  ("@#@",["int8"],"numeric"),
  ("|",["_int4","int4"],"_int4"),
  ("|",["_int4","_int4"],"_int4")]

def lookup (symbol : Name) (args : List Name) : Option Name := do
  let [entry] := operators.filter (fun r => r.1 == symbol && r.2.1 == args) | none
  return entry.2.2

theorem registered (h : lookup op args = some result) :
    (op,args,result) ∈ operators := by
  unfold lookup at h
  generalize he : operators.filter (fun r => r.1 == op && r.2.1 == args) = entries at h
  match entries with
  | [] => simp at h
  | [⟨n,ts,r⟩] =>
    have hem : (n,ts,r) ∈ operators.filter (fun x => x.1 == op && x.2.1 == args) := by simp [he]
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hem
    simp at h
    exact hem.2.1 ▸ hem.2.2 ▸ h ▸ hem.1
  | _ :: _ :: _ => simp at h

private def prefixArg (op : Name) (e : Advanced.Expr) : Option Name := do
  match op,e with
  | "%%",.literal (.text s) | "%#",.literal (.text s) =>
    guard (CallBindings.hstoreInput s)
    return "hstore"
  | "#",_ => guard (vector e); return "_int4"
  | "@#@",.literal (.int n) | "!=-",.literal (.int n) =>
    guard (n ≤ 2147483647)
    return "int8"
  | _,_ => none

private def vectorOp : Advanced.Expr → Option (Name × Name)
  | .pgScalar (.operatorCall ⟨[],symbol,_⟩ false) [a,b] => do
    guard (vector a)
    if let .literal (.int n) := b then
      guard (n ≤ 2147483647)
      return (symbol,"int4")
    if let .literal (.text s) := b then
      guard (intVector s)
    else guard (vector b)
    return (symbol,"_int4")
  | _ => none

private def operatorInfo (symbol : Name) (args : List Name) (result : Name) := Json.mkObj [
  ("operator",toJson symbol),("arguments",toJson args),("result",toJson result)]

private def operatorPlan (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let name := alias.getD "?column?"
  match e with
  | .cast (.pgScalar (.operatorCall ⟨[],"<@>",_⟩ false) [a,b]) ⟨.numeric,[precision,scale]⟩ =>
    guard (point a && point b && 0 < precision && precision ≤ 1000 && scale ≤ 1000)
    guard (lookup "<@>" ["point","point"] == some "float8")
    let target := "numeric(" ++ toString precision ++ "," ++ toString scale ++ ")"
    return scalar "point-distance" (alias.getD "numeric") target extensions
      [operatorInfo "<@>" ["point","point"] "float8"]
  | .pgScalar (.operatorCall ⟨[],symbol,_⟩ true) [arg] =>
    let input ← prefixArg symbol arg
    let result ← lookup symbol [input]
    return scalar "prefix-operator" name result extensions [operatorInfo symbol [input] result]
  | .pgScalar (.operatorCall ⟨[],"~~",_⟩ false) [.row xs,.row ys] =>
    -- The stock text pattern operator has no btree comparison strategy.
    -- For a row of length one PG can use a scalar operator directly.
    guard (xs.length ≥ 2 && xs.length == ys.length && xs.length ≤ 100 &&
      (xs ++ ys).all (fun x => x matches .literal (.text _)))
    return {
      rule := "row-comparison-strategy", fields := [], issue := some "0A000",
      details := [operatorInfo "~~" ["text","text"] "bool"]}
  | _ =>
    let (arg,label,result) ← match e with
      | .call ["array_dims"] [x] => some (x,alias.getD "array_dims","text")
      | .binary .eq x y => do guard (vector y); pure (x,name,"bool")
      | _ => some (e,name,"_int4")
    let (symbol,ty) ← vectorOp arg
    let opResult ← lookup symbol ["_int4",ty]
    guard (opResult == "_int4" || arg == e)
    let output := if arg == e then opResult else result
    return scalar "intarray-operator" label output extensions [operatorInfo symbol ["_int4",ty] opResult]

private def arrayArgument (e : Advanced.Expr) : Option Name := do
  if let .cast (.array []) ⟨.array .int,[]⟩ := e then return "_int4"
  let .array _ := e | none
  let t ← CallBindings.literal e
  guard (["_int4","_numeric","_text"].contains t.type)
  return t.type

/-- With an explicit variadic array, the first argument of
formarray must already have its element type. Only fully determined
arguments enter this test. In particular it cannot reject unknowns. -/
def elementIssue (actual element : Name) : Option String :=
  if actual == element then none else some "42883"

theorem elementIssue_iff (actual element : Name) :
    elementIssue actual element = none ↔ actual = element := by simp [elementIssue]

private def variadic (e : Advanced.Expr) (alias : Option Name) : Option Plan := do
  let .pgScalar (.quantifiedCall .variadic [n] ns []) es := e | none
  guard (ns.length == es.length && ns.all Option.isNone)
  let arr ← arrayArgument (← es.getLast?)
  let elem ← CallResolution.elementOf arr
  guard (CallResolution.arrayOf elem == some arr)
  let (args,output,issue) ← match n,es with
    | "vari",[_] => do guard (arr == "_int4"); pure ([arr],"void",none)
    | "myleast",[_] => some ([arr],elem,none)
    | "formarray",[x,_] => do
      let t ← CallBindings.literal x
      guard (["int4","numeric","text"].contains t.type)
      pure ([t.type,arr],arr,elementIssue t.type elem)
    | _,_ => none
  let binding := Json.mkObj [("function",toJson n),("arguments",toJson args),
    ("array",toJson arr),("element",toJson elem)]
  return {
    rule := "variadic-array", premises := variadics, issue, details := [binding],
    fields := if issue.isSome then [] else [column (alias.getD n) output]}

private def scope : Advanced.From → Option (List CallBindings.Field)
  | .join .cross left right .none
  | .join .cross left right .comma => do
    let .derived .. := left | none
    let fields ← CallBindings.scope (some left)
    let n ← CallBindings.series right
    guard ((fields.lookup n).isNone)
    return (n,"int4") :: fields
  | f => do
    let .derived .. := f | none
    CallBindings.scope (some f)

private def fieldType (fields : List CallBindings.Field) : Advanced.Expr → Option Name
  | .column none n none => do
    let t ← fields.lookup n
    guard (["int4","text"].contains t)
    return t
  | _ => none

private def sortKey (fields : List CallBindings.Field) (clause : WindowSortClause)
    (e : Advanced.Expr) : Option Name := do
  let t ← match e with
    | .binary .add x (.literal (.int n)) => do
      guard (fieldType fields x == some "int4" && n ≤ 2147483647)
      return "int4"
    | x => fieldType fields x
  if !clause.direction.stock then
    let .usingOperator op := clause.direction | none
    guard (op.qualifiers.isEmpty && ["~<~","~>~"].contains op.symbol && t == "text")
  return t

/-- The parser stores sort expressions after ordinary inputs. A DISTINCT
aggregate may order only by expressions already in its argument list.
All arguments in this projection are unqualified bound columns. -/
def boundColumn : Advanced.Expr → Option Name
  | .column none n none => some n
  | _ => none

def ordersCovered (args keys : List Advanced.Expr) : Bool :=
  let inputs := args.filterMap boundColumn
  keys.all fun k => (boundColumn k).any inputs.contains

theorem ordersCovered_iff (args keys : List Advanced.Expr) :
    ordersCovered args keys = true ↔ ∀ k ∈ keys, ∃ a ∈ args, ∃ n, boundColumn k = some n ∧ boundColumn a = some n := by
  simp only [ordersCovered,List.all_eq_true]
  constructor
  · intro h k hk
    have matched := h k hk
    cases key : boundColumn k with
    | none => simp [key] at matched
    | some n =>
      simp [key,List.mem_filterMap] at matched
      obtain ⟨a,ha,arg⟩ := matched
      exact ⟨a,ha,n,rfl,arg⟩
  · intro h k hk
    obtain ⟨a,ha,n,key,arg⟩ := h k hk
    simp [key,List.mem_filterMap]
    exact ⟨a,ha,arg⟩

private def aggregate (fields : List CallBindings.Field) (item : Advanced.SelectItem) :
    Option (Field × Bool × Json) := do
  let .expression e alias := item | none
  guard (alias.all TableNamespace.idOK)
  let (distinct,n,ns,sorts,es) ← match e with
    | .pgScalar (.quantifiedCall .distinct [n] ns sorts) es => some (true,n,ns,sorts,es)
    | .pgScalar (.orderedCall [n] ns sorts) es => some (false,n,ns,sorts,es)
    | .call [n] es => some (false,n,es.map (fun _ => none),[],es)
    | _ => none
  guard (ns.all Option.isNone && es.length == ns.length + sorts.length &&
    ["aggfns","aggfstr","my_avg","my_sum"].contains n)
  let args := es.take ns.length
  let keys := es.drop ns.length
  let types ← args.mapM (fieldType fields)
  let call ← CallBindings.invoke [n] (ns.map fun _ => none) (types.map CallBindings.Term.ofType)
  let [site] := call.sites | none
  guard (site.choice.declaration.kind == "a" && site.choice.targets == types)
  let kinds ← (sorts.zip keys).mapM fun (s,k) => sortKey fields s k
  let ok := !distinct || ordersCovered args keys
  let evidence := Json.mkObj [("binding",site.json), ("distinct",toJson distinct),
    ("sortTypes",toJson kinds), ("distinctOrderSatisfied",toJson ok)]
  return (column (alias.getD n) call.value.type,ok,evidence)

private def aggregatePlan (items : List Advanced.SelectItem) (src : Advanced.From) : Option Plan := do
  let fields ← scope src
  let sites ← items.mapM (aggregate fields)
  let ok := sites.all (·.2.1)
  return {
    rule := "aggregate-inputs",premises := aggregates,details := sites.map (·.2.2),
    fields := if ok then sites.map Prod.fst else [],issue := if ok then none else some "42P10"}

private def evaluate (q : Advanced.Query) : Option Plan := do
  if q.recursive then
    guard (InitialCatalog.Recursive.recursiveWindow? q).isSome
    let c ← InitialCatalog.Recursive.check? q
    return {rule := "recursive-window",fields := ← c.val.mapM original}
  let ⟨.select ⟨items,src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (!items.isEmpty && items.length ≤ 1664)
  if let some fromItem := src then
    if let [.expression (.call ["row_to_json"] [.pgScalar (.recordStar [n]) []]) alias] := items then
      let .rangeFunction e (some a) [] false true := fromItem | none
      guard (a == n && alias.all TableNamespace.idOK &&
        (CallBindings.series (.rangeFunction e (some a) [] false false)).isSome)
      return scalar "ordinality-record" (alias.getD "row_to_json") "json" []
        [Json.mkObj [("range",toJson n),("record",toJson ["int4","int8"])]]
    return ← aggregatePlan items fromItem
  let [.expression e alias] := items | none
  guard (alias.all TableNamespace.idOK)
  if e matches .pgScalar (.xml _) _ | .pgScalar (.document _) _ then
    let x ← InitialCatalog.Xml.decide? q
    match x.result with
    | .ok out => return {rule := "xml-input",fields := ← out.mapM original,premises := InitialCatalog.Xml.conditions}
    | .error code => return {rule := "xml-input",fields := [],issue := some code,premises := InitialCatalog.Xml.conditions}
  variadic e alias <|> operatorPlan e alias

private def viewPlan (name : Name) (q : Advanced.Query) : Option Plan := do
  guard (TableNamespace.idOK name && !name.startsWith "pg_")
  let p ← evaluate q
  guard (["xml-input","aggregate-inputs"].contains p.rule && decide (p.fields.map (·.name)).Nodup)
  return {p with view := some name}

def prepare : Advanced.Statement → Option Plan
  | .query q => evaluate q
  | .view (.create none n [] q) => viewPlan n q
  | .view (.define v) => do
    guard (v.schema.isNone && v.aliases.isEmpty && !v.recursive && v.options.isEmpty &&
      v.persistence == .permanent && v.checkOption.isNone && v.into.isNone)
    viewPlan v.name v.query
  | _ => none

structure Certificate (src : String) (stmt : Advanced.Statement) where
  compact : CallResolution.compact src = true
  plan : Plan
  derived : prepare stmt = some plan

theorem Certificate.unique (c d : Certificate src stmt) : c.plan = d.plan :=
  Option.some.inj (c.derived.symm.trans d.derived)

def check? (src : String) (stmt : Advanced.Statement) : Option (Certificate src stmt) := do
  if h : CallResolution.compact src then
    match e : prepare stmt with
    | some p => return ⟨h,p,e⟩
    | none => none
  else none

end SQLean.SelectContract.ScalarOperands
