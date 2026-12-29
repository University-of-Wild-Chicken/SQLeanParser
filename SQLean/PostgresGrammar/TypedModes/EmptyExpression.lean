import SQLean.SelectContract.MalformedInput
import SQLean.PostgresGrammar.TypedModes.Initial
import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Routines
import SQLean.AggregateContract.Checker
import SQLean.WindowContract.Spec

/-!
A PL/pgSQL expression fragment is a SELECT without the leading keyword.
These additional rules apply only in an explicitly empty SQL and PL
namespace. Like parse_analyze_fixedparams, they neither plan nor evaluate
expressions. In particular, a valid zero-target SELECT has zero columns.
-/
namespace SQLean.PostgresGrammar.TypedModes.EmptyExpression
open Advanced SelectContract

def profile := "sqlean-pg16-empty-expression-v0.1"

def closed (ctx : Context) : Bool :=
  ctx.catalog.any List.isEmpty && ctx.variables.any List.isEmpty &&
    ctx.parameters.isEmpty && ctx.typeCatalog.isNone

inductive Issue where
  | defaultValue | nonInteger | subqueryColumns | predicate | xmlDocument | noncollatable
  | noColumn | noParameter | noFunction | noRelation | noType | frameOrder
  | numericInput | temporalInput | setReturning
  deriving Repr, DecidableEq

def Issue.info : Issue → String × String
  | .defaultValue => ("42601","DEFAULT is not allowed in this expression")
  | .nonInteger => ("42601","An ordinal reference must be an integer")
  | .subqueryColumns => ("42601","A scalar or array subquery requires one target column")
  | .predicate => ("42804","This predicate must be boolean")
  | .xmlDocument => ("42804","An XML document is required")
  | .noncollatable => ("42804","The expression type does not support COLLATE")
  | .noColumn => ("42703","The empty scope has no matching input column")
  | .noParameter => ("42P02","No positional parameter is bound")
  | .noFunction => ("42883","No visible function has this signature")
  | .noRelation => ("42P01","The relation does not exist in the empty catalog")
  | .noType => ("42704","The type does not exist in the stock catalog")
  | .frameOrder => ("42P20","This window frame requires an ORDER BY clause")
  | .numericInput => ("22P02","Invalid numeric input syntax")
  | .temporalInput => ("22007","Invalid date or time input syntax")
  | .setReturning => ("0A000","SQL/JSON cannot return a set")

inductive Outcome where
  | rejected (reason : Issue)
  | projected (columns : List OutputColumn)

private def emptyQuery (q : Advanced.Query) := q == {body := .select {items := []}}

/-- A short decimal with no exponent cannot overflow during transformation. -/
def finiteDecimal (s : String) : Bool :=
  decimalLexeme s && s.length ≤ 64 && s.toList.all (fun c => c.isDigit || c == '.')

private def number : Advanced.Expr → Bool
  | .decimal s => finiteDecimal s
  | .literal (.int n) => n ≤ 2147483647
  | _ => false

/-- Follow the first transformed operand, rather than searching an AST
for a DEFAULT which might be preceded by another error. For a SubLink,
the child query is analyzed before the test expression. -/
def leading : Advanced.Expr → Option Issue
  -- AT TIME ZONE lowers to timezone(zone, value). The zone comes first.
  | .pgScalar .atTimeZone [_,zone] => leading zone
  | .setToDefault => some .defaultValue
  | .column none n none => if Initial.nameOK n then some .noColumn else none
  | .parameter (.numbered n) => if 0 < n && n ≤ 65535 then some .noParameter else none
  | .unary _ a | .binary _ a _ | .collate a _ | .isNull a _ | .fieldSelect a _
  | .pattern a .. | .regex a .. | .inList a _ | .distinctFrom a .. | .cast a ⟨.int,[]⟩ =>
    leading a
  | .between .setToDefault ..
  | .pgScalar (.symmetricBetween _) [.setToDefault,_,_]
  | .pgScalar (.booleanTest ..) [.setToDefault]
  | .pgScalar (.document _) [.setToDefault]
  | .pgScalar (.normalized ..) [.setToDefault]
  | .pgScalar (.jsonTest ..) [.setToDefault]
  | .pgScalar (.escapedLike ..) (.setToDefault :: _)
  | .pgScalar (.similar ..) (.setToDefault :: _)
  | .pgScalar (.quantifiedOperator _ _ false) [.setToDefault,_]
  | .pgScalar .exponent [.setToDefault,_]
  | .pgScalar .complement [.setToDefault] => some .defaultValue
  | .pgScalar (.quantifiedOperator _ _ true) [.setToDefault,.scalarQuery q]
  | .scalarQuery q | .arrayQuery q | .pgScalar .expressionStar [.scalarQuery q] =>
    if emptyQuery q then some .subqueryColumns else none
  | _ => none

def predicateIssue (e : Advanced.Expr) := if number e then some Issue.predicate else leading e

def literalIssue (raw : String) (t : DataType) : Option Issue := do
  if let .named ns n := t.name then
    guard (Initial.nameOK n && t.modifiers.isEmpty && InitialCatalog.hasType? ns n == some false)
    return .noType
  guard (decide (DataTypeWellFormed t) && MalformedInput.malformedInput raw)
  match t.name with
  | .real | .doublePrecision | .numeric => return .numericInput
  | .time | .timeTZ | .timestamp | .timestampTZ | .interval | .intervalRange _ =>
    guard (MalformedInput.unknownTemporalWord raw)
    return .temporalInput
  | _ => none

/-- A stock type name may admit a coercion call. The two SQL string
functions here have no zero-argument overload in the stock catalog. -/
def missingZero (path : List Name) : Bool := Id.run do
  let some n := builtinName path | return false
  return Initial.nameOK n && (["overlay","substring"].contains n ||
    (!InitialCatalog.routineNames.contains n && !InitialCatalog.catalogNames.contains n))

private def returningIssue (ret : Option JsonReturning) : Option Issue := do
  let (t,0) ← (← ret).written | none
  guard t.setOf
  -- Resolve the target before rejecting SETOF.
  if let .named ns n := t.base.name then
    guard (Initial.nameOK n && InitialCatalog.hasType? ns n == some false)
    return .noType
  guard (t.base.modifiers.isEmpty && [.int,.text,.bool,.smallInt,.bigInt].contains t.base.name)
  return .setReturning

def targetIssue : Advanced.Expr → Option Issue
  | .cast (.literal (.text raw)) t => literalIssue raw t
  | .pgScalar (.modifiedTypeLiteral (.named ns n) _ _) _ =>
    if Initial.nameOK n && InitialCatalog.hasType? ns n == some false then some .noType else none
  | .binary .and a _ | .binary .or a _ | .unary .not a => predicateIssue a
  | .caseExpr none ((test,_) :: _) _ => predicateIssue test
  | .pgScalar (.xml (.root ..)) (a :: _) => if number a then some .xmlDocument else leading a
  | .collate a _ => if number a then some .noncollatable else leading a
  | .filteredAggregate (.call _ []) predicate => predicateIssue predicate
  | .filteredAggregate (.pgScalar (.jsonAggregate _) [.setToDefault]) .setToDefault => some .defaultValue
  | .call path [] | .pgScalar (.quantifiedCall .star path [] []) []
  | .pgScalar (.appliedWindow _) [.call path []] =>
    if missingZero path then some .noFunction else none
  | .pgScalar (.withinGroup _) [.call _ [],.setToDefault] => some .defaultValue
  | .pgScalar (.jsonConstruct (.object [] _ _ ret)) []
  | .pgScalar (.jsonConstruct (.array [] _ ret)) [] =>
    returningIssue ret
  | e => leading e

def relationMissing : Advanced.From → Bool
  | .table name none [] none => Initial.nameOK name && !InitialCatalog.relationNames.contains name
  | _ => false

private def loneFunction : Advanced.From → Option Advanced.Expr
  | .rangeFunction call none [] _ false => some call
  | .functionTable spec [call] => do
    guard (spec.rowsFrom && spec.descriptors == [[]] && spec.outerDescriptor.isEmpty &&
      spec.alias.isNone && spec.aliases.isEmpty && !spec.ordinality)
    return call
  | _ => none

private def xmlIssue (spec : XmlTableSpec) (args : List Advanced.Expr) : Option Issue := do
  guard (args.length == spec.arity)
  let values := args.drop spec.namespaces.length
  -- PostgreSQL transforms the row path and document before namespaces
  -- and per-column default values, despite lexical namespace order.
  guard (spec.namespaces.length ≤ 1)
  let path :: doc :: _ := values | none
  if let some issue := leading path then return issue
  guard (number doc)
  if number path then return .xmlDocument
  match path with
  | .contextValue .currentDate => return .xmlDocument
  | .exists q => guard (emptyQuery q); return .xmlDocument
  | _ => none

private def rangeIssue : Advanced.Expr → Option Issue
  | .pgScalar (.quantifiedCall ..) (.setToDefault :: _)
  | .pgScalar (.treat _) [.setToDefault]
  | .pgScalar (.jsonAggregate _) [.setToDefault]
  | .pgScalar (.jsonConstruct (.array ..)) (.setToDefault :: _)
  | .pgScalar (.xml _) (.setToDefault :: _) => some .defaultValue
  | .pgScalar (.jsonAggregate (.object ..)) [key,.setToDefault]
  | .pgScalar (.jsonConstruct (.object ..)) [key,.setToDefault] =>
    if number key then some .defaultValue else none
  | .pgScalar (.xml (.existsPath ..)) [path,doc] =>
    if number path && number doc then some .noFunction else none
  | .pgScalar (.jsonArrayQuery ..) [.scalarQuery q] =>
    if emptyQuery q then some .subqueryColumns else none
  | e => targetIssue e

def sourceIssue : Advanced.From → Option Issue
  | .xmlTable spec args .. => xmlIssue spec args
  | .join _ left _ _ => if relationMissing left then some .noRelation else none
  | f => (loneFunction f).bind rangeIssue

private def scalarFunction : Advanced.Expr → Bool
  | .pgScalar (.xml (.element _ [] 0)) [] | .pgScalar (.xml (.pi _ false)) []
  | .pgScalar (.jsonConstruct (.array [] _ none)) []
  | .pgScalar (.jsonConstruct (.object [] _ _ none)) [] => true
  | _ => false

/-- No preceding range source is visible inside this lateral child. -/
def leftChild : Advanced.From → Option Advanced.Query
  | .derivedAnonymous q true => some q
  | .derived q name [] true => if Initial.nameOK name then some q else none
  | _ => none

/-- A single independent definition without ORDER BY. GROUPS and a
distance-based RANGE require an ordering before offsets are transformed. -/
def frame? (d : NamedWindow) (args : List Advanced.Expr) : Option WindowFrame := do
  let s := d.specification
  guard (WindowContract.exactName d.name && s.inherited.isNone && s.arity == args.length &&
    s.ordering.isEmpty && s.partitionCount == 0)
  let f ← s.frame
  guard f.legal
  return f

def frameIssue (d : NamedWindow) (args : List Advanced.Expr) : Option Issue := do
  let s := d.specification
  guard (WindowContract.exactName d.name && s.inherited.isNone && s.arity == args.length)
  if s.ordering.isEmpty && s.partitionCount > 0 then return ← leading (← args.head?)
  if !s.ordering.isEmpty then return ← leading (← args[s.partitionCount]?)
  let f ← frame? d args
  if f.mode == .groups || (f.mode == .range && f.arity > 0) then return .frameOrder
  if f.mode == .rows && f.arity > 0 then return ← leading (← args.head?)
  none

def groupIssue (gs : List Advanced.Expr) : Option Issue := do
  let shape ← AggregateContract.groupingShape gs
  let key ← shape.keys.head?
  if let .decimal s := key then
    guard (finiteDecimal s)
    return .nonInteger
  leading key

private def emptySelect : Advanced.Select := {items := []}

private def zero (src : Advanced.From) : Advanced.QueryBody :=
  .select {items := [],source := some src}

private def single (e : Advanced.Expr) (alias : Option Name) : Advanced.QueryBody :=
  .select {items := [.expression e alias]}

/-- Use the same offset and ORDER BY requirements as a ranking function
over the declaration. Its result is unused because the target list is empty. -/
private def frameSelection (f : WindowFrame) :=
  WindowContract.selectFrame .empty .empty ⟨.rowNumber,false,{},some f⟩ [] [] []

private def collationColumn (alias : Option Name) : OutputColumn :=
  ⟨alias.getD "pg_collation_for",⟨.text,true⟩,ScalarType.text.defaultCollation⟩

/-- Each rule fixes the complete SELECT form, including the absence of
earlier clauses. No child failure is inferred from a failed proof search. -/
inductive Derivation : Advanced.QueryBody → Outcome → Prop where
  | distinct (issue : leading key = some why) :
      Derivation (.select {items := [],distinctOn := key :: rest}) (.rejected why)
  | group (issue : groupIssue gs = some why) :
      Derivation (.select {items := [],groupBy := gs}) (.rejected why)
  | having (issue : predicateIssue test = some why) :
      Derivation (.select {items := [],having := some test}) (.rejected why)
  | window (issue : frameIssue d args = some why) :
      Derivation (.namedWindows emptySelect [d] args) (.rejected why)
  | windowEmpty (independent : frame? d [] = some f)
      (checked : frameSelection f = .ok selection) :
      Derivation (.namedWindows emptySelect [d] []) (.projected [])
  | target (issue : targetIssue e = some why) : Derivation (single e alias) (.rejected why)
  | source (issue : sourceIssue src = some why) : Derivation (zero src) (.rejected why)
  | scalarRange (call : loneFunction src = some e) (scalar : scalarFunction e = true)
      (typed : ExprValidCore NoSubqueries [] [] .empty e ty refs)
      (collation : ExprCollationValidCore NoSubqueries .basicV37 [] [] .empty e ty coll) :
      Derivation (zero src) (.projected [])
  | lateral (child : leftChild src = some q) (typed : SelectValid .basicV37 [] [] q out) :
      Derivation (zero src) (.projected [])
  | join (child : leftChild left = some q) (typed : SelectValid .basicV37 [] [] q out)
      (missing : relationMissing right = true) :
      Derivation (zero (.join kind left right condition)) (.rejected .noRelation)
  | grouped (typed : AggregateContract.Valid .basicV37 [] [] {body := body} out) :
      Derivation body (.projected out)
  | collationFor (lexical : finiteDecimal s = true)
      (numeric : ExprValidCore NoSubqueries [] [] .empty (.decimal s) (some ⟨.numeric [],false⟩) []) :
      Derivation (single (.pgScalar .collationFor [.decimal s]) alias) (.projected [collationColumn alias])

private def source? (src : Advanced.From) : Option {out // Derivation (zero src) out} := do
  if let some c := (sourceIssue src).attach then return ⟨_,.source c.property⟩
  if let some e := (loneFunction src).attach then
    if scalar : scalarFunction e.val then
      let .ok cert := checkCompleteExpr 1024 .basicV37 [] .empty e.val | none
      return ⟨_,.scalarRange e.property scalar cert.valid cert.collationValid⟩
  if let some child := (leftChild src).attach then
    let .ok cert := SelectContract.checkQuery .basicV37 [] [] child.val | none
    return ⟨_,.lateral child.property cert.valid⟩
  match h : src with
  | .join _ l r _ =>
    let child ← (leftChild l).attach
    if missing : relationMissing r then
      let .ok cert := SelectContract.checkQuery .basicV37 [] [] child.val | none
      return ⟨_,h.symm ▸ Derivation.join child.property cert.valid missing⟩
    none
  | _ => none

private def grouped (body : Advanced.QueryBody) : Option {out // Derivation body out} := do
  let .ok cert := AggregateContract.check .basicV37 [] [] {body := body} | none
  return ⟨_,.grouped cert.valid⟩

def analyze (body : Advanced.QueryBody) : Option {out // Derivation body out} := do
  match h : body with
  | .select ⟨[],none,none,[],none,false,key :: _⟩ =>
    let c ← (leading key).attach
    return ⟨_,h.symm ▸ Derivation.distinct c.property⟩
  | .select ⟨[],none,none,gs,none,false,[]⟩ =>
    if let some c := (groupIssue gs).attach then
      return ⟨_,h.symm ▸ Derivation.group c.property⟩
    grouped body
  | .select ⟨[],none,none,[],some e,false,[]⟩ =>
    let c ← (predicateIssue e).attach
    return ⟨_,h.symm ▸ Derivation.having c.property⟩
  | .namedWindows ⟨[],none,none,[],none,false,[]⟩ [d] args =>
    if let some c := (frameIssue d args).attach then
      return ⟨_,h.symm ▸ Derivation.window c.property⟩
    if noneWritten : args = [] then
      let f ← (frame? d []).attach
      match selected : frameSelection f.val with
      | .ok _ => return ⟨_,by subst args; rw [h]; exact Derivation.windowEmpty f.property selected⟩
      | .error _ => none
    none
  | .select ⟨[],some src,none,[],none,false,[]⟩ =>
    let c ← source? src
    return ⟨c.val,by rw [h]; exact c.property⟩
  | .select ⟨[.expression e alias],none,none,[],none,false,[]⟩ =>
    guard (alias.all Initial.nameOK)
    if let some c := (targetIssue e).attach then return ⟨.rejected c.val,by rw [h]; exact Derivation.target c.property⟩
    match arg : e with
    | .pgScalar .collationFor [.decimal s] =>
      if ok : finiteDecimal s then
        have lex := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        if fits : LiteralInput.numericFits s = true then
          return ⟨.projected [collationColumn alias],by
            rw [h,arg]; exact Derivation.collationFor ok (.decimal lex fits)⟩
      none
    | .pgScalar (.jsonAggregate _) _ => grouped body
    | _ => none
  | _ => none

structure Certificate (ctx : Context) (q : Advanced.Query) where
  outcome : Outcome
  environment : closed ctx = true
  plain : q = {body := q.body}
  proof : Derivation q.body outcome

def decide? (ctx : Context) (q : Advanced.Query) : Option (Certificate ctx q) := do
  if env : closed ctx then
    match h : q with
    | ⟨body,[],false,[],none,none,[],false⟩ =>
      let c ← analyze body
      return ⟨c.val,env,by rw [h],by rw [h]; exact c.property⟩
    | _ => none
  else none

end SQLean.PostgresGrammar.TypedModes.EmptyExpression
