import SQLean.AdvancedParser
import SQLean.InitialCatalog.Routines
import Lean.Data.Json
import SQLean.RoutineContract.Spec

/-! SQL functions over stock catalogs, including information_schema.sql
and the polymorphic prosrc rows in pg_proc.dat. Types reflect the 16.15 pg_type, pg_attribute,
pg_proc and pg_operator rows. No SQL function is run. In the quoted
array fragment the element and array symbols denote the same type family. -/
namespace SQLean.RoutineContract.InformationSQL
open Advanced SelectContract

inductive Atom where
  | int2 | int4 | oid | attr | typ | char | name | text | bool | unknown
  | vector | pair | arr | elem | nonArray
  deriving BEq, DecidableEq, Repr

def Atom.label : Atom → String
  | .int2 => "smallint" | .int4 => "integer" | .oid => "oid"
  | .attr => "pg_attribute" | .typ => "pg_type" | .char => "char"
  | .name => "name" | .text => "text" | .bool => "boolean"
  | .unknown => "unknown" | .vector => "int2vector" | .pair => "record"
  | .arr => "anyarray" | .elem => "anyelement" | .nonArray => "anynonarray"

private def declarationType : Advanced.TypeName → Option Atom
  | .int => some .int4
  | .smallInt => some .int2
  | .text => some .text
  | .named ns name => do
    guard (ns.all (· == "pg_catalog"))
    match name with
    | "oid" => some .oid
    | "int2" => some .int2
    | "int4" => some .int4
    | "pg_type" => some .typ
    | "pg_attribute" => some .attr
    | "anyelement" => some .elem
    | "anynonarray" => some .nonArray
    | "anyarray" => some .arr
    | _ => none
  | _ => none

structure Signature where
  inputs : List Atom
  results : List Atom
  fields : List Name

def Signature.textFamily (s : Signature) : Bool :=
  s.results == [.text] && (s.inputs == [.elem] || s.inputs == [.nonArray,.text] ||
    s.inputs == [.text,.nonArray])

def Signature.concrete (s : Signature) : Bool :=
  s.fields.isEmpty && s.inputs.all (fun a => ![Atom.arr,.elem,.nonArray].contains a)

def signature? (r : Routine) : Option Signature := do
  guard (r.schema.all (· == "public") && exactIdentifier r.name &&
    r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.length ≤ 100 && signatureNamesValid r && agreesWithOutputs r &&
    ((r.arguments.filterMap (·.name)).eraseDups.length == (r.arguments.filterMap (·.name)).length) &&
    r.arguments.all (fun a => (a.mode == .input || a.mode == .output) && a.name.all exactIdentifier &&
      a.type.modifiers.isEmpty) &&
    r.properties.all (fun p => p matches .volatility _ | .strict _ | .parallelSafety _))
  let inputs ← (inputArgs r).mapM (fun a => declarationType a.type.name)
  match r.result with
  | .scalar ⟨t,[]⟩ =>
    guard (outputArgs r).isEmpty
    let result ← declarationType t
    guard ([Atom.int4,.oid,.text].contains result)
    let s : Signature := ⟨inputs,[result],[]⟩
    guard (s.concrete || s.textFamily)
    return s
  | .setOf ⟨.named ns "record",[]⟩ =>
    let fields ← (outputArgs r).mapM (·.name)
    let results ← (outputArgs r).mapM (fun a => declarationType a.type.name)
    guard (ns.all (· == "pg_catalog") && inputs == [.arr] && results == [.elem,.int4])
    return ⟨inputs,results,fields⟩
  | _ => none

private def field? : Atom → Name → Option Atom
  | .attr, "atttypid" | .typ, "typbasetype" => some .oid
  | .attr, "atttypmod" | .typ, "typtypmod" => some .int4
  | .typ, "typtype" => some .char
  | .pair, "x" => some .int2
  | .pair, "n" => some .int4
  | _, _ => none

private def call? : List Name → List Atom → Option Atom
  | ["pg_catalog","format_type"], [.oid,.int4] => some .text
  | ["pg_catalog","upper"], [.text] => some .text
  | ["pg_catalog","current_database"], [] => some .name
  | ["pg_catalog","pg_encoding_max_length"], [.int4] => some .int4
  | ["pg_catalog","array_lower"], [.arr,.int4]
  | ["pg_catalog","array_upper"], [.arr,.int4] => some .int4
  | ["information_schema","_pg_char_max_length"], [.oid,.int4] => some .int4
  | _, _ => none

private def sameOrOid (a b : Atom) : Bool :=
  (a == b && [Atom.int2,.int4,.oid,.name,.text].contains a) ||
    ((a == .oid && b == .int4) || (a == .int4 && b == .oid))

private def binary? : BinOp → Atom → Atom → Option Atom
  | .eq, a, b => do guard (sameOrOid a b); return .bool
  | .or, .bool, .bool | .lt, .int4, .int4 => some .bool
  | .sub, .int4, .int4 | .mul, .int4, .int4 => some .int4
  | _, _, _ => none

abbrev Scope := List (Name × Atom)

/-- SQL expression inference with positional argument references and a
single relation scope. All CASE arms with a known type must agree.
Null constants are contextual, with all-null CASE left outside this rule. -/
def expr? : Nat → List Atom → Scope → Advanced.Expr → Option Atom
  | 0, _, _, _ => none
  | fuel+1, args, scope, e => do
    let infer := expr? fuel args scope
    match e with
    | .null => return .unknown
    | .column none n none => scope.lookup n
    | .parameter (.numbered k) => guard (0 < k); args[k-1]?
    | .fieldSelect x n => field? (← infer x) n
    | .literal (.int n) => guard (0 ≤ n && n ≤ 2147483647); return .int4
    | .unary .neg x => guard ((← infer x) == .int4); return .int4
    | .binary .eq x (.literal (.text s)) =>
      guard ((← infer x) == .char && s.utf8ByteSize == 1)
      return .bool
    | .binary op x y => binary? op (← infer x) (← infer y)
    | .pgScalar (.operatorCall op false) [x,y] =>
      guard ((op.qualifiers == [] && !op.decorated && [">>","&"].contains op.symbol) ||
        (op.qualifiers == ["pg_catalog"] && op.decorated && ["+","-"].contains op.symbol))
      guard ((← infer x) == .int4 && (← infer y) == .int4)
      return .int4
    | .cast (.pgScalar .exponent [x,y]) ⟨.int,[]⟩ =>
      guard ((← infer x) == .int4 && (← infer y) == .int4)
      return .int4
    | .substring .similar [x,.literal (.text _),.literal (.text esc)] =>
      guard ((← infer x) == .text && esc.utf8ByteSize == 1)
      return .text
    | .inList x values =>
      guard (!values.isEmpty && (← infer x) == .oid)
      for y in values do guard ((← infer y) == .int4)
      return .bool
    | .caseExpr test arms (some fallback) =>
      let subject ← test.mapM infer
      let mut ty ← infer fallback
      for (p,v) in arms do
        let guardType ← infer p
        guard (subject.elim (guardType == .bool) (fun key => sameOrOid key guardType))
        let t ← infer v
        if ty == .unknown then ty := t
        guard (t == .unknown || ty == t)
      guard (!arms.isEmpty && ty != .unknown)
      return ty
    | .call names xs => call? names (← xs.mapM infer)
    | .subscript array [.index pos] =>
      guard ((← infer array) == .arr && (← infer pos) == .int4)
      return .elem
    | .scalarQuery ⟨.select ⟨[.expression x none],some (.table "pg_database" none [] (some "pg_catalog")),
        some p,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      let inner := expr? fuel args [("datname",.name),("encoding",.int4)]
      guard ((← inner p) == .bool)
      let t ← inner x
      guard ([Atom.name,.int4].contains t)
      return t
    | _ => none

/-- Resolve the set-returning anyarray call on pg_index.indkey (int2vector).
The result descriptor is (x int2,n int4). The derived alias, its projected
column and both field references must all resolve in their own scope. -/
private def projectedField? (args : List Atom) (q : Advanced.Query) : Option Name := do
  let ⟨.select ⟨[.expression (.fieldSelect (.column (some a) c none) field) none],
      some (.derived sub alias [] false),
      some (.binary .eq (.fieldSelect (.column (some b) d none) test) rhs),[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | none
  let ⟨.select ⟨[.expression (.call ["information_schema","_pg_expandarray"] [arg]) (some out)],
      some (.table "pg_index" none [] (some "pg_catalog")),some p,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := sub | none
  guard (exactIdentifier alias && exactIdentifier out && a == alias && b == alias && c == out && d == out)
  let inner := expr? 64 args [("indexrelid",.oid),("indkey",.vector)]
  guard ((← inner arg) == .vector && (← inner p) == .bool)
  guard (sameOrOid (← field? .pair test) (← expr? 64 args [] rhs))
  return field

def indexQuery? (args : List Atom) (q : Advanced.Query) : Option Atom := do
  field? .pair (← projectedField? args q)

def arrayQuery? (args : List Atom) (q : Advanced.Query) : Option (List Atom) := do
  let ⟨.select ⟨items,some (.rangeFunction (.call ["pg_catalog","generate_series"] values)
    (some owner) [col] false false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ := q | none
  guard (exactIdentifier owner && exactIdentifier col &&
    (← values.mapM (expr? 64 args [])) == [.int4,.int4,.int4])
  items.mapM fun item => do
    let .expression e none := item | none
    expr? 64 args [(col,.int4)] e

/-- Typed lexical output in the SQL-language prosrc rows of pg_proc.dat.
The input must be a numbered text argument or a polymorphic argument
explicitly cast to the built-in text type. The second rule is conditional
on an ordinary type with a working output function. It does not silently
coerce an operand at an overloaded operator or quote call. -/
private def textArg (args : List Atom) : Advanced.Expr → Bool
  | .parameter (.numbered n) => n > 0 && args[n-1]? == some .text
  | .cast (.parameter (.numbered n)) ⟨.named (some "pg_catalog") "text",[]⟩ =>
    n > 0 && (args[n-1]?).any (fun a => a == .elem || a == .nonArray)
  | _ => false

def textQuery (args : List Atom) (q : Advanced.Query) : Bool :=
  match q with
  | ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    match e with
    | .call ["pg_catalog",n] [x] =>
      (n == "quote_literal" || n == "quote_nullable") && textArg args x
    | .pgScalar (.operatorCall ⟨["pg_catalog"],"||",true⟩ false) [x,y] =>
      textArg args x && textArg args y
    | _ => false
  | _ => false

inductive BodyValid (s : Signature) : RoutineBody → Prop where
  | direct (monomorphic : s.concrete = true) (typed : expr? 64 s.inputs [] e = some t)
      (result : s.results = [t]) : BodyValid s (.directReturn e)
  | atomic (monomorphic : s.concrete = true) (typed : indexQuery? s.inputs q = some t)
      (result : s.results = [t]) : BodyValid s (.atomic [.query q] none)
  | quoted (family : s.inputs = [.arr]) (typed : arrayQuery? s.inputs q = some s.results) :
      BodyValid s (.quoted [.query q])

  | text (family : s.textFamily = true) (typed : textQuery s.inputs q = true) :
      BodyValid s (.quoted [.query q])

structure Certificate (r : Routine) where
  signature : Signature
  resolved : signature? r = some signature
  access : bodyAccessSupported r = true
  valid : BodyValid signature r.body

def check? (r : Routine) : Option (Certificate r) := do
  match h : signature? r with
  | none => none
  | some s =>
    if access : bodyAccessSupported r then
      match body : r.body with
      | .directReturn e =>
        if mono : s.concrete then
          match ht : expr? 64 s.inputs [] e with
          | some t =>
            if same : s.results = [t] then
              return ⟨s,h,access,body.symm ▸ BodyValid.direct mono ht same⟩
            else none
          | none => none
        else none
      | .atomic [.query q] none =>
        if mono : s.concrete then
          match ht : indexQuery? s.inputs q with
          | some t =>
            if same : s.results = [t] then
              return ⟨s,h,access,body.symm ▸ BodyValid.atomic mono ht same⟩
            else none
          | none => none
        else none
      | .quoted [.query q] =>
        if family : s.inputs = [.arr] then
          if typed : arrayQuery? s.inputs q = some s.results then
            return ⟨s,h,access,body.symm ▸ BodyValid.quoted family typed⟩
          else none
        else if family : s.textFamily then
          if typed : textQuery s.inputs q then
            return ⟨s,h,access,body.symm ▸ BodyValid.text family typed⟩
          else none
        else none
      | _ => none
    else none

/-- All existing SQL and non-SQL overloads of these five names in the
fresh cluster. pg_proc identities include the schema. We certify only new
public declarations, so no stock row is replaced. -/
def overloads : List LanguageRoutineContract.Identity :=
  [⟨"information_schema","_pg_expandarray",[2277]⟩,
   ⟨"pg_catalog","anytextcat",[2776,25]⟩,
   ⟨"pg_catalog","quote_literal",[25]⟩,
   ⟨"pg_catalog","quote_literal",[2283]⟩,
   ⟨"pg_catalog","quote_nullable",[25]⟩,
   ⟨"pg_catalog","quote_nullable",[2283]⟩,
   ⟨"pg_catalog","textanycat",[25,2776]⟩]

def inventory? (d : RoutineDeclaration) (fresh : List Name → Option LanguageRoutineContract.State) :
    Option LanguageRoutineContract.State := do
  guard (d.schema.all (· == "public") && d.languages == ["sql"] && !d.replace)
  let existing := overloads.filter (·.name == d.name)
  guard (!existing.isEmpty)
  let s ← fresh [d.name]
  return {s with existing}


/-- Explicit stock instantiations. The declaration chooses the positions
and the relationship between its input and result types. A report is
issued only after resolving the original PostgreSQL polymorphic signature
for every element in this domain. -/
def domain : List (String × ScalarType) :=
  [("integer",.int32),("bigint",.int64),("numeric",.numeric []),("boolean",.bool),
   ("text",.text),("json",.json),("date",.date)]

def arguments (s : Signature) (e : ScalarType) : List ScalarType :=
  if s.textFamily then s.inputs.map fun a => if a == .text then .text else e
  else [.array e]

def results (s : Signature) (e : ScalarType) : List ScalarType :=
  if s.textFamily then [.text] else [e,.int32]

private def resolvedResults (r : Routine) : Option (List ScalarType) := do
  match r.result with
  | .scalar t => return [← routineType t]
  | .setOf _ => (outputArgs r).mapM (fun a => routineType a.type)
  | _ => none

def Bound (r : Routine) (s : Signature) (e : ScalarType) : Prop :=
  ∃ concrete, invocationRoutine r (some (arguments s e)) (arrayPolymorphic r) none = .ok concrete ∧
    (inputArgs concrete).mapM (fun a => routineType a.type) = some (arguments s e) ∧
    resolvedResults concrete = some (results s e)

private def bind? (r : Routine) (s : Signature) (e : ScalarType) : Option (PLift (Bound r s e)) := do
  match h : invocationRoutine r (some (arguments s e)) (arrayPolymorphic r) none with
  | .error _ => none
  | .ok concrete =>
    if types : (inputArgs concrete).mapM (fun a => routineType a.type) = some (arguments s e) ∧
        resolvedResults concrete = some (results s e) then
      return ⟨⟨concrete,h,types⟩⟩
    else none

private def bindAll (r : Routine) (s : Signature) : (members : List (String × ScalarType)) →
    Option (PLift (∀ v ∈ members, Bound r s v.2))
  | [] => some ⟨by simp⟩
  | v :: vs => do
    let head ← bind? r s v.2
    let tail ← bindAll r s vs
    return ⟨by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x; exact head.down
      · exact tail.down x h⟩

structure Family (r : Routine) where
  certificate : Certificate r
  symbolic : certificate.signature.concrete = false
  resolved : ∀ v ∈ domain, Bound r certificate.signature v.2

def family? (r : Routine) : Option (Family r) := do
  let c ← check? r
  if h : c.signature.concrete = false then
    return ⟨c,h,(← bindAll r c.signature domain).down⟩
  else none

/-- A concrete text call also needs the supplied vector to match a
certified specialization exactly. In particular there is no inference
of a polymorphic parameter from the result type. -/
structure TextCall (r : Routine) (actual : List ScalarType) where
  family : Family r
  output : family.certificate.signature.textFamily = true
  member : actual ∈ domain.map (fun v => arguments family.certificate.signature v.2)

theorem TextCall.resolution (p : TextCall r actual) :
    ∃ concrete, invocationRoutine r (some actual) (arrayPolymorphic r) none = .ok concrete ∧
      (inputArgs concrete).mapM (fun a => routineType a.type) = some actual ∧
      resolvedResults concrete = some [.text] := by
  obtain ⟨v,member,h⟩ := List.mem_map.mp p.member
  rw [← h]
  simpa [Bound,results,p.output] using p.family.resolved v member

private def member? (actual : List ScalarType) :
    (xs : List (List ScalarType)) → Option (PLift (actual ∈ xs))
  | [] => none
  | x :: xs => do
    if h : actual = x then return ⟨List.mem_cons.mpr (.inl h)⟩
    return ⟨List.mem_cons.mpr (.inr (← member? actual xs).down)⟩

def textCall? (r : Routine) (actual : List ScalarType) : Option (TextCall r actual) := do
  let f ← family? r
  if output : f.certificate.signature.textFamily then
    let vectors : List (List ScalarType) := domain.map (fun v => arguments f.certificate.signature v.2)
    return ⟨f,output,(← member? actual vectors).down⟩
  else none

open Lean (Json toJson)

def obligation? (r : Routine) : Option Json := do
  let f ← family? r
  let s := f.certificate.signature
  let text := s.textFamily
  let rule := if text then "qualified-text-output" else "array-range"
  let conditions := [
    "The public SQL routine was registered and selected. A concrete call requires resolved positional arguments under stock PostgreSQL 16.15 types, functions, operators and collations. Execution and value errors remain external.",
    if text then "The polymorphic input is an ordinary stock scalar with a text output conversion."
    else "The input is an ordinary stock array, with its element type bound to the anyelement output."]
  return Json.mkObj [
    ("kind","polymorphic"),("stage","conditional-sql-body"),("rule",toJson rule),
    ("specialization",Json.mkObj [("resolver","invocationRoutine"),("inputOrder","declaration"),
      ("callerSupplied",false),("scope","Exact declared input positions for the listed stock element types."),
      ("elementTypes",toJson (domain.map Prod.fst))]),
    ("conditions",toJson conditions),
    ("obligations",toJson (["registered-declaration","resolved-input-types","simple-family-oid"] ++
      (if text then ["stock-scalar-text-cast"] else ["ordinary-array-element"]) ++
      (if s.inputs.contains .nonArray then ["non-array-element"] else []))),
    ("inputs",toJson (s.inputs.zipIdx.map fun (t,i) => Json.mkObj [
      ("position",toJson (i+1)),("type",toJson t.label)])),
    ("setReturning",toJson (!s.fields.isEmpty)),("routineKind","function"),
    ("declaredOutputs",toJson s.fields),("resultTypes",toJson (s.results.map (·.label)))]


/-- Complete fresh pg_catalog row names and procedure names. Negative
projection needs more information than positive field lookup. PostgreSQL
also tries a one-argument function or a type name as a field spelling. -/
structure Names where
  fields : Name → Option (List Name)
  routines : List Name

def informationHelpers : List Name :=
  ["_pg_char_max_length","_pg_char_octet_length","_pg_datetime_precision","_pg_expandarray",
   "_pg_index_position","_pg_interval_type","_pg_numeric_precision","_pg_numeric_precision_radix",
   "_pg_numeric_scale","_pg_truetypid","_pg_truetypmod"]

private def ordinaryField (n : Name) : Bool :=
  exactIdentifier n && !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n

private def absentField (names : Names) (t : Atom) (n : Name) : Bool :=
  ordinaryField n && !names.routines.contains n && !InitialCatalog.catalogNames.contains n &&
    match t with
    | .attr => (names.fields "pg_attribute").any (fun fields => !fields.contains n)
    | .typ => (names.fields "pg_type").any (fun fields => !fields.contains n)
    | .pair => (field? t n).isNone
    | _ => false

inductive Issue where
  | parameter | incompatible | field | overload
  deriving BEq, Repr

def Issue.code : Issue → String
  | .parameter => "42P02"
  | .incompatible => "42804"
  | .field => "42703"
  | .overload => "42883"

private def directIssue? (names : Names) (r : Routine) (s : Signature)
    (e : Advanced.Expr) : Option Issue := do
  let infer := expr? 64 s.inputs []
  match e with
  | .fieldSelect (.parameter (.numbered n)) field =>
    guard (n > 0 && absentField names (← s.inputs[n-1]?) field)
    return .field
  | .caseExpr none [(predicate,.parameter (.numbered n))] (some other) =>
    guard ((← infer predicate) == .bool)
    if n > s.inputs.length then return .parameter
    guard (n > 0 && s.inputs[n-1]? == some .int4 && (other matches .literal (.bool _)))
    return .incompatible
  | .call ["pg_catalog","pg_encoding_max_length"]
      [.scalarQuery ⟨.select ⟨[.expression (.column none name none) none],
        some (.table "pg_database" none [] (some "pg_catalog")),_,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩] =>
    -- FROM precedes the target list, which in turn precedes WHERE. A
    -- routine input with the same name can supply an unqualified column.
    let fields ← names.fields "pg_database"
    guard (ordinaryField name && name != "pg_database" && !fields.contains name &&
      !(inputArgs r).any (fun a => a.name == some name))
    return .field
  | .call ["information_schema",name] [a,b] =>
    guard (exactIdentifier name && !informationHelpers.contains name)
    guard ((← infer a) == .oid && (← infer b) == .int4)
    return .overload
  | .pgScalar (.operatorCall ⟨[],"&",false⟩ false) [x,.literal (.bool _)] =>
    guard ((← infer x) == .int4)
    return .overload
  | _ => none

private def issue? (names : Names) (r : Routine) (s : Signature) : Option Issue := do
  match r.body with
  | .directReturn e => directIssue? names r s e
  | .atomic [.query q] none =>
    let n ← projectedField? s.inputs q
    guard (absentField names .pair n)
    return .field
  | _ => none

structure Rejection (names : Names) (r : Routine) where
  signature : Signature
  resolved : signature? r = some signature
  concrete : signature.concrete = true
  access : bodyAccessSupported r = true
  issue : Issue
  reason : issue? names r signature = some issue

def refute? (names : Names) (r : Routine) : Option (Rejection names r) := do
  match h : signature? r with
  | some s =>
    if ok : s.concrete = true ∧ bodyAccessSupported r = true then
      match why : issue? names r s with
      | some error => return ⟨s,h,ok.1,ok.2,error,why⟩
      | none => none
    else none
  | none => none

/-! Concrete invocation failures. SQL-language registration may leave analysis
of a polymorphic quoted body to the first call. Only consider a fixed vector
after the same specialization used for the positive judgments succeeded. -/

/-- Complete homogeneous argument OIDs of binary pg_catalog.&. These include
macaddr and macaddr8, even when a scalar profile does not expose them. A
TEXT operand has identity and direct implicit casts only. All candidate
targets are concrete base types. The native gate checks both inventories. -/
def bitAndTargets : List Nat := [20,21,23,774,829,869,1560]

def implicitFromText : List Nat := [19,1042,1043,2205]

def TextCandidate (oid : Nat) : Prop := oid = 25 ∨ oid ∈ implicitFromText

theorem noTextBitAnd : ∀ oid ∈ bitAndTargets, ¬ TextCandidate oid := by
  simp [bitAndTargets, TextCandidate, implicitFromText]

private def missingSlot (args : List Atom) : Advanced.Expr → Bool
  | .parameter (.numbered n)
  | .cast (.parameter (.numbered n)) ⟨.named (some "pg_catalog") "text",[]⟩ =>
    args.length < n && n ≤ 2147483647
  | _ => false

/-- Resolve arguments left to right before selecting an operator or function.
A pg_catalog-qualified, single-argument function spelling can also denote a
type coercion, so absence from pg_proc alone is insufficient. -/
private def textFailure? (args : List Atom) : Advanced.Expr → Option Issue
  | .call ["pg_catalog",n] [x] => do
    guard (exactIdentifier n)
    if missingSlot args x then return .parameter
    guard (textArg args x && !InitialCatalog.routineNames.contains n &&
      !InitialCatalog.catalogNames.contains n)
    return .overload
  | .pgScalar (.operatorCall ⟨["pg_catalog"],symbol,true⟩ false) [x,y] => do
    guard (symbol == "||" || symbol == "&")
    if missingSlot args x then return .parameter
    guard (textArg args x)
    if missingSlot args y then return .parameter
    guard (textArg args y && symbol == "&")
    return .overload
  | _ => none

private def intConst : Advanced.Expr → Bool
  | .literal (.int n) => 0 ≤ n && n ≤ 2147483647
  | _ => false

/-- The range call resolves to generate_series(int4,int4,int4) before any
target expression. Do not reject a reference naming its column, its whole
row, or a named argument. The first valid subscript must use its int4
column before we can report a missing parameter in the second target. -/
private def callFailure? (r : Routine) (s : Signature) (q : Advanced.Query) : Option Issue := do
  match q with
  | ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard s.textFamily
    textFailure? s.inputs e
  | ⟨.select ⟨[.expression (.subscript (.parameter (.numbered 1)) [.index (.column none field none)]) none,
      .expression next none],some (.rangeFunction (.call ["pg_catalog","generate_series"] [a,b,c])
        (some owner) [col] false false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (s.inputs == [.arr] && intConst a && intConst b && intConst c &&
      exactIdentifier owner && exactIdentifier col && ordinaryField field)
    if field != col then
      guard (field != owner && !(allArgs r).any (fun arg => arg.name == some field))
      return .field
    guard (missingSlot s.inputs next)
    return .parameter
  | _ => none

private def vectorLabels (s : Signature) (element : String) : List String :=
  if s.textFamily then s.inputs.map fun a => if a == .text then "text" else element
  else [element ++ "[]"]

/-- Bind the supplied type spellings to the same concrete OIDs as the
caller decoder. The document must describe exactly an empty table set and
an invocation. Additional namespaces or registration data disable the rule. -/
private def fixedVector? (source : String) : Option (List ScalarType) := do
  let doc ← (Json.parse source).toOption
  let raw ← (doc.getObjVal? "routineInvocationTypes").toOption
  guard (doc == Json.mkObj [("tables",Json.arr #[]), ("routineInvocationTypes",raw)])
  let labels : List String ← (Lean.fromJson? raw).toOption
  labels.mapM fun label => do
    let t ← (Advanced.parseDataType label).toOption
    guard (DataTypeWellFormed t)
    return (← routineType t).unmodified

structure InvalidCall (r : Routine) (actual : List ScalarType) (source : String) where
  signature : Signature
  selected : signature? r = some signature
  symbolic : signature.concrete = false
  access : bodyAccessSupported r = true
  element : String × ScalarType
  admitted : element ∈ domain
  supplied : fixedVector? source = some actual
  positions : actual = arguments signature element.2
  specialization : Bound r signature element.2
  query : Advanced.Query
  body : r.body = .quoted [.query query]
  error : Issue
  reason : callFailure? r signature query = some error
  operators : ∀ oid ∈ bitAndTargets, ¬ TextCandidate oid
  arrayRejected : arrayQuery? signature.inputs query ≠ some signature.results
  textRejected : textQuery signature.inputs query = false

theorem InvalidCall.resolution (p : InvalidCall r actual source) :
    ∃ concrete, invocationRoutine r (some actual) (arrayPolymorphic r) none = .ok concrete ∧
      (inputArgs concrete).mapM (fun a => routineType a.type) = some actual ∧
      resolvedResults concrete = some (results p.signature p.element.2) := by
  obtain ⟨concrete,h,args,outputs⟩ := p.specialization
  refine ⟨concrete,?_,?_,outputs⟩
  · rw [p.positions]; exact h
  · rw [p.positions]; exact args

theorem InvalidCall.refutes (p : InvalidCall r actual source) : ¬ BodyValid p.signature r.body := by
  rw [p.body]
  intro h
  cases h with
  | quoted _ ht => exact p.arrayRejected ht
  | text _ ht => simp [p.textRejected] at ht

theorem InvalidCall.excludesCertificate (p : InvalidCall r actual source) :
    ¬ Nonempty (Certificate r) := by
  rintro ⟨c⟩
  have unique : c.signature = p.signature := Option.some.inj (c.resolved.symm.trans p.selected)
  exact p.refutes (unique ▸ c.valid)

def invalidCall? (r : Routine) (actual : List ScalarType) (source : String) :
    Option (InvalidCall r actual source) := do
  match selected : signature? r with
  | none => none
  | some s =>
    if ok : s.concrete = false ∧ bodyAccessSupported r = true then
      match body : r.body with
      | .quoted [.query q] =>
        match issue : callFailure? r s q with
        | none => none
        | some error =>
          if rejected : arrayQuery? s.inputs q ≠ some s.results ∧ textQuery s.inputs q = false then
            for member : v in domain do
              if positions : actual = arguments s v.2 then
                if snap : fixedVector? source = some actual then
                  let bound ← bind? r s v.2
                  return ⟨s,selected,ok.1,ok.2,v,member,snap,positions,bound.down,q,body,
                    error,issue,noTextBitAnd,rejected.1,rejected.2⟩
            none
          else none
      | _ => none
    else none

def InvalidCall.report (p : InvalidCall r actual source) : Json :=
  Json.mkObj [("resolver","invocationRoutine"),("elementType",toJson p.element.1),
    ("inputTypes",toJson (vectorLabels p.signature p.element.1)),("sqlstate",toJson p.error.code)]

def invalidConditions := [
  "Concrete SQL body analysis for the supplied input vector after routine selection. Registration and execution are separate judgments.",
  "PostgreSQL 16.15 stock pg_catalog types, functions, operators and implicit casts, with unmodified SQL-language parameter and column resolution."]

end SQLean.RoutineContract.InformationSQL
