import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Routines
import SQLean.SelectContract.LiteralInput
import SQLean.RoutineContract.Spec

/-! SQL-standard routine bodies in the initial PostgreSQL catalog. The
declaration OIDs below are local to this judgment. They confer no general
permission to convert names to object identifiers or to plan a call.

The system columns follow PostgreSQL 16.15 catalog/pg_{description,
shdescription,class,ts_config,ts_config_map}.h. The range functions use the
OUT descriptors of pg_proc.dat, OIDs 3713, 3715 and 6183. -/
namespace SQLean.RoutineContract.CatalogSQL
open Advanced SelectContract

private def oid := ScalarType.catalogAtom .oid
private def dictionary := ScalarType.catalogAtom .regdictionary
private def config := ScalarType.catalogAtom .regconfig

/-- Resolve only the unmodified OIDs in this scalar and record fragment.
In particular the caller cannot provide a type from an alternative schema. -/
def declarationType : Advanced.TypeName → Option ScalarType
  | .int => some .int32
  | .bigInt => some .int64
  | .numeric => some (.numeric [])
  | .text => some .text
  | .bool => some .bool
  | .name => some .name
  | .named ns n => do
    guard (ns.all (· == "pg_catalog"))
    match n with
    | "oid" => some oid
    | "bool" => some .bool
    | "inet" => some (.catalogAtom .inet)
    | "pg_lsn" => some (.catalogAtom .pgLsn)
    | "regclass" => some (.catalogAtom .regclass)
    | "regnamespace" => some (.catalogAtom .regnamespace)
    | "regdictionary" => some dictionary
    | "regconfig" => some config
    | "xml" => some (.catalogAtom .xml)
    | _ => none
  | .array t => do
    let a ← declarationType t
    guard (!a.isArray)
    return .array a
  | _ => none

structure Signature where
  inputs : List ScalarType
  results : List ScalarType
  outColumns : List OutputColumn
  inputNames : List (Option Name)

def signature? (r : Routine) : Option Signature := do
  guard (r.schema.all (· == "public") && exactIdentifier r.name &&
    r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.arguments.length ≤ 100 && signatureNamesValid r && agreesWithOutputs r &&
    r.arguments.all (fun a => (a.mode == .input || a.mode == .output) && a.name.all exactIdentifier &&
      a.type.modifiers.isEmpty) &&
    r.properties.all (fun p => p matches .volatility _ | .strict _ | .parallelSafety _ | .cost _))
  let labels := (inputArgs r).map (·.name)
  let inputs ← (inputArgs r).mapM (fun a => declarationType a.type.name)
  let outColumns ← (outputArgs r).mapM fun a => do
    let n ← a.name
    let t ← declarationType a.type.name
    return (⟨n,⟨t,true⟩,t.defaultCollation⟩ : OutputColumn)
  match r.result with
  | .scalar ⟨t,[]⟩ =>
    guard outColumns.isEmpty
    return ⟨inputs,[← declarationType t],[],labels⟩
  | .setOf ⟨.named ns "record",[]⟩ =>
    guard (ns.all (· == "pg_catalog") && 1 < outColumns.length)
    return ⟨inputs,outColumns.map (·.type.base),outColumns,labels⟩
  | _ => none

abbrev Fields := List (Name × ScalarType)

structure Binding where
  owner : Name
  columns : Fields
  complete : Bool

/-- pg_class is a projection, so it supports field lookup but never star
expansion. No missing field of a projection can fall through to an outer
or argument binding. -/
def relation? : Name → Option Fields
  | "pg_description" => some [("objoid",oid),("classoid",oid),("objsubid",.int32),("description",.text)]
  | "pg_shdescription" => some [("objoid",oid),("classoid",oid),("description",.text)]
  | "pg_class" => some [("oid",oid),("relname",.name),("relnamespace",oid),
      ("relkind",.catalogAtom .internalChar)]
  | "pg_ts_config" => some [("oid",oid),("cfgname",.name),("cfgnamespace",oid),("cfgowner",oid),("cfgparser",oid)]
  | "pg_ts_config_map" => some [("mapcfg",oid),("maptokentype",.int32),("mapseqno",.int32),("mapdict",oid)]
  | _ => none

def rangeResult? : Name → List ScalarType → Option Fields
  | "ts_parse", [.catalogAtom .oid,.text] => some [("tokid",.int32),("token",.text)]
  | "ts_token_type", [.catalogAtom .oid] => some [("tokid",.int32),("alias",.text),("description",.text)]
  | "ts_debug", [.catalogAtom .regconfig,.text] =>
    some [("alias",.text),("description",.text),("token",.text),("dictionaries",.array dictionary),
          ("dictionary",dictionary),("lexemes",.array .text)]
  | _, _ => none

private def range? (inferArg : Advanced.Expr → Option ScalarType) :
    Advanced.From → Option Binding
  | .rangeFunction (.call names args) alias [] _ false => do
    let callee ← builtinName names
    let fields ← rangeResult? callee (← args.mapM inferArg)
    let owner := alias.getD callee
    guard (exactIdentifier owner)
    return ⟨owner,fields,true⟩
  | _ => none

private def source? (inferArg : Advanced.Expr → Option ScalarType) :
    Advanced.From → Option (List Binding)
  | .table name alias [] ns => do
    let owner := alias.getD name
    guard (ns.all (· == "pg_catalog") && exactIdentifier owner)
    return [⟨owner,← relation? name,name != "pg_class"⟩]
  | .join .cross left right .none
  | .join .cross left right .comma => do
    let a ← range? inferArg left
    let b ← range? inferArg right
    guard (a.owner != b.owner)
    return [a,b]
  | other => do return [← range? inferArg other]

private def field? (current outer : List Binding) (owner : Option Name) (name : Name) : Option ScalarType := do
  match owner with
  | some table =>
    let [source] := (current ++ outer).filter (·.owner == table) | none
    source.columns.lookup name
  | none =>
    let [t] := current.filterMap (fun source => source.columns.lookup name) | none
    return t

/-- The OID alias casts are implicit in pg_cast. No conversion across
unrelated types and no string input procedure is implicit in this test. -/
private def equality (a b : ScalarType) : Bool :=
  let ids := [oid,config,dictionary,.catalogAtom .regnamespace,.catalogAtom .regclass]
  (ids.contains a && ids.contains b) ||
    (a == b && [ScalarType.name,.int32,.int64,.bool,.text].contains a)

/-- Concrete OFFSET signatures. PostgreSQL selects BIGINT for network
addresses and NUMERIC for WAL locations. An untyped operand would need
a distinct operator-resolution and literal-input derivation. -/
private def offset? (op : BinOp) (left right : ScalarType) : Option ScalarType := do
  match op,left,right with
  | .sub,.catalogAtom .inet,.catalogAtom .inet => return .int64
  | .sub,.catalogAtom .pgLsn,.catalogAtom .pgLsn => return .numeric []
  | .add,.catalogAtom .inet,t | .add,t,.catalogAtom .inet | .sub,.catalogAtom .inet,t =>
    guard (t == .int32 || t == .int64)
    return .catalogAtom .inet
  | .add,.catalogAtom .pgLsn,t | .add,t,.catalogAtom .pgLsn | .sub,.catalogAtom .pgLsn,t =>
    guard (t == .int32 || t == .int64 || t == .numeric [])
    return .catalogAtom .pgLsn
  | _,_,_ => none

private def scalar? (name : Name) (args : List ScalarType) : Option ScalarType := do
  match name, args with
  | "get_current_ts_config", [] => return config
  | "ts_lexize", [a,.text] =>
    guard (a == oid || a == dictionary)
    return .array .text
  | "xpath", [.text,.catalogAtom .xml] | "xpath", [.text,.catalogAtom .xml,.array .text] =>
    return .array (.catalogAtom .xml)
  | "xpath_exists", [.text,.catalogAtom .xml] | "xpath_exists", [.text,.catalogAtom .xml,.array .text] =>
    return .bool
  | "pg_relation_size", [.catalogAtom .regclass] | "pg_relation_size", [.catalogAtom .regclass,.text] =>
    return .int64
  | _, _ => none

private def simpleRelation (name : Name) : Bool :=
  exactIdentifier name && name.toList.head?.any (fun c => c.isLower || c == '_') &&
    name.toList.all (fun c => c.isLower || c.isDigit || c == '_')

private def ordinary (name : Name) : Bool :=
  exactIdentifier name && !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains name

private def literalCast? (value : String) (target : ScalarType) : Bool :=
  match target with
  | .catalogAtom .regnamespace => value == "pg_catalog" || value == "public"
  | .catalogAtom .regclass => simpleRelation value && SQLean.InitialCatalog.relationNames.contains value
  | .array .text => LiteralInput.classify (.array .text) value == .accepted
  | _ => false

/- Check correlated reads under a fresh, disjoint range namespace. Outer
references must be qualified and the only argument references are numbered.
A range-function argument cannot depend on a sibling range. -/
mutual
  def expression? : Nat → List ScalarType → List Binding → List Binding →
      Advanced.Expr → Option ScalarType
    | 0, _, _, _, _ => none
    | fuel+1, params, current, outer, e => do
      let inferArg := expression? fuel params current outer
      match e with
      | .column owner name none => field? current outer owner name
      | .parameter (.numbered i) => guard (i > 0); params[i-1]?
      | .literal (.int n) => guard (0 ≤ n && n ≤ 2147483647); return .int32
      | .binary .eq a b => guard (equality (← inferArg a) (← inferArg b)); return .bool
      | .binary .and a b =>
        guard ((← inferArg a) == .bool && (← inferArg b) == .bool)
        return .bool
      | .binary op a b => offset? op (← inferArg a) (← inferArg b)
      | .isNull a _ => discard (inferArg a); return .bool
      | .cast a ⟨t,[]⟩ =>
        let dest ← declarationType t
        if let .literal (.text s) := a then guard (literalCast? s dest)
        else
          let src ← inferArg a
          -- Explicit conversion to text is available even for operands
          -- which cannot be coerced implicitly in overload selection.
          guard ((src == oid && dest == dictionary) ||
            (dest == .text && (src == .int32 || src == .catalogAtom .internalChar)))
        return dest
      | .call names args =>
        let name ← builtinName names
        -- In this arity the fork name has exactly one TEXT target.
        if let [rel,.literal (.text _)] := args then
          guard (name == "pg_relation_size")
          return ← scalar? name [← inferArg rel,.text]
        scalar? name (← args.mapM inferArg)
      | .scalarQuery q | .arrayQuery q =>
        let [t] ← query? fuel params (current ++ outer) q | none
        if e matches .arrayQuery _ then
          guard (!t.isArray)
          return .array t
        return t
      | _ => none

  def query? : Nat → List ScalarType → List Binding → Advanced.Query → Option (List ScalarType)
    | 0, _, _, _ => none
    | fuel+1, params, outer, q => do
      let ⟨.select ⟨items,some src,predicate,[],none,false,[]⟩,[],false,order,limit,none,[],false⟩ := q | none
      guard (!items.isEmpty && items.length ≤ 1664)
      let current ← source? (expression? fuel params [] []) src
      guard (current.all fun a => !outer.any (·.owner == a.owner))
      let inferItem := expression? fuel params current outer
      if let some p := predicate then guard ((← inferItem p) == .bool)
      if let some count := limit then
        let .literal (.int n) := count | none
        guard (0 ≤ n && n ≤ 2147483647)
      for key in order do
        guard (key.direction matches .basic _)
        match key.expr, items with
        | .column none n none, [.expression target (some label)] =>
          -- A single projected label wins over matching input names in
          -- ORDER BY. The admitted scalar types have stock B-tree ordering.
          guard (n == label && [ScalarType.int32,.bool,.text].contains (← inferItem target))
        | _,_ =>
          guard (key.expr matches .column (some _) _ none | .isNull ..)
          guard ([ScalarType.int32,.bool].contains (← inferItem key.expr))
      if let [.all none none] := items then
        guard (current.all (·.complete))
        return current.flatMap (fun range => range.columns.map Prod.snd)
      items.mapM fun item => do
        let .expression e alias := item | none
        guard (alias.all exactIdentifier)
        inferItem e
end

/-- SQL-language parameter resolution follows ordinary column lookup.
Lower an unqualified input name to its numbered position only when the
single complete catalog row has neither a matching attribute nor a
whole-row reference. A projected row such as pg_class cannot establish
that premise. -/
private def namedPredicate? (s : Signature) (q : Advanced.Query) : Option Advanced.Query := do
  let ⟨.select ⟨items,some src,some (.binary .eq left (.column none key none)),[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | none
  guard ((src matches .table ..) && ordinary key)
  let [binding] ← source? (expression? 64 s.inputs [] []) src | none
  guard (binding.complete && binding.owner != key && (binding.columns.lookup key).isNone)
  let [(_,pos)] := s.inputNames.zipIdx.filter (fun p => p.1 == some key) | none
  let eq := Advanced.Expr.binary .eq left (.parameter (.numbered (pos+1)))
  return {body := .select {items,source := some src,whereClause := some eq}}

/-- The result OIDs must agree in positional order, without assuming that a
composite or assignment cast exists. Cardinality and all function effects
remain execution conditions. -/
inductive BodyValid (s : Signature) : RoutineBody → Prop where
  | direct (typed : expression? 64 s.inputs [] [] e = some t)
      (result : s.results = [t]) : BodyValid s (.directReturn e)
  | atomic (typed : query? 64 s.inputs [] q = some s.results) :
      BodyValid s (.atomic [.query q] none)
  | named (unbound : query? 64 s.inputs [] q = none) (bound : namedPredicate? s q = some lowered)
      (typed : query? 64 s.inputs [] lowered = some s.results) :
      BodyValid s (.atomic [.query q] none)

structure Certificate (r : Routine) where
  signature : Signature
  resolved : signature? r = some signature
  access : bodyAccessSupported r = true
  body : BodyValid signature r.body

def check? (r : Routine) : Option (Certificate r) := do
  match h : signature? r with
  | none => none
  | some s =>
    if access : bodyAccessSupported r then
      match body : r.body with
      | .directReturn e =>
        match ht : expression? 64 s.inputs [] [] e with
        | some t =>
          if same : s.results = [t] then
            return ⟨s,h,access,body.symm ▸ BodyValid.direct ht same⟩
          else none
        | none => none
      | .atomic [.query q] none =>
        if typed : query? 64 s.inputs [] q = some s.results then
          return ⟨s,h,access,body.symm ▸ BodyValid.atomic typed⟩
        else if unbound : query? 64 s.inputs [] q = none then
          match bound : namedPredicate? s q with
          | none => none
          | some lowered =>
            if typed : query? 64 s.inputs [] lowered = some s.results then
              return ⟨s,h,access,body.symm ▸ BodyValid.named unbound bound typed⟩
            else none
        else none
      | _ => none
    else none

/-! First failures of SQL-standard bodies in the fresh catalog. The
positive checker deliberately covers only a subset of PostgreSQL typing.
Failure of that checker is not a reason to reject a definition. The rules
below first identify an independent binding, coercion, or descriptor error. -/

namespace Offset

inductive TypeOid where
  | inet | lsn | int4 | int8 | decimal
  deriving DecidableEq, BEq, Repr

def TypeOid.scalar : TypeOid → ScalarType
  | .inet => .catalogAtom .inet
  | .lsn => .catalogAtom .pgLsn
  | .int4 => .int32
  | .int8 => .int64
  | .decimal => .numeric []

def type? : ScalarType → Option TypeOid
  | .catalogAtom .inet => some .inet
  | .catalogAtom .pgLsn => some .lsn
  | .int32 => some .int4
  | .int64 => some .int8
  | .numeric [] => some .decimal
  | _ => none

def TypeOid.fixed : TypeOid → Bool
  | .inet | .lsn => true
  | _ => false

/-- INET and PG_LSN have no outgoing implicit casts on this snapshot.
When either occurs in a known operand, it must therefore retain its OID.
List all binary + and - rows having one of those argument OIDs. -/
def inventory (add : Bool) : List (TypeOid × TypeOid) :=
  if add then [(.int8,.inet),(.inet,.int8),(.decimal,.lsn),(.lsn,.decimal)]
  else [(.inet,.int8),(.inet,.inet),(.lsn,.decimal),(.lsn,.lsn)]

/-- The only non-identity implicit casts from the input OIDs into an
operand OID of these candidates. Integer widths and direction matter. -/
def accepts (actual target : TypeOid) : Bool :=
  actual == target || match actual, target with
    | .int4, .int8 | .int4, .decimal | .int8, .decimal => true
    | _, _ => false

def miss (add : Bool) (a b : TypeOid) : Bool :=
  (inventory add).all fun pair => !(accepts a pair.1 && accepts b pair.2)

theorem noCandidate (h : miss add a b = true) :
    ∀ row ∈ inventory add, ¬ (accepts a row.1 = true ∧ accepts b row.2 = true) := by
  intro row member both
  unfold miss at h
  have rejected := List.all_eq_true.mp h row member
  simp [both.1,both.2] at rejected

/-- In this finite fragment, the independent search rejects exactly those
pairs for which the positive offset judgment has no result type. -/
theorem agrees (add : Bool) (a b : TypeOid) :
    (a.fixed || b.fixed) = true →
    (miss add a b = true ↔ offset? (if add then .add else .sub) a.scalar b.scalar = none) := by
  cases add <;> cases a <;> cases b <;> decide

def resolve? (add : Bool) (a b : TypeOid) : Option TypeOid := do
  let [(left,right)] := (inventory add).filter (fun p => accepts a p.1 && accepts b p.2) | none
  match left,right with
  | .inet,.inet => return .int8
  | .lsn,.lsn => return .decimal
  | _,_ => return if left.fixed then left else right

/-- For every represented operand pair, the result of concrete overload
selection (including the result OID) equals the positive judgment. -/
theorem resultAgrees (add : Bool) (a b : TypeOid) :
    (a.fixed || b.fixed) = true →
    (resolve? add a b).map TypeOid.scalar = offset? (if add then .add else .sub) a.scalar b.scalar := by
  cases add <;> cases a <;> cases b <;> decide

end Offset

inductive Issue where
  | absentColumn (field : Name)
  | ambiguousColumn (field : Name)
  | missingOwner (owner : Name)
  | unknownRegclass (name : Name)
  | parameter (position : Nat)
  | relationFork
  | arrayInput
  | arrayDegree (width : Nat)
  | recordDegree (actual expected : Nat)
  | offset (add : Bool) (left right : Offset.TypeOid)
      (fixed : (left.fixed || right.fixed) = true)
      (absent : Offset.miss add left right = true)

def Issue.code : Issue → String
  | .absentColumn _ => "42703"
  | .ambiguousColumn _ => "42702"
  | .missingOwner _ | .unknownRegclass _ => "42P01"
  | .parameter _ => "42P02"
  | .relationFork | .offset .. => "42883"
  | .arrayInput => "22P02"
  | .arrayDegree _ => "42601"
  | .recordDegree .. => "42P13"

def Issue.rule : Issue → String
  | .absentColumn _ => "unbound-column"
  | .ambiguousColumn _ => "ambiguous-column"
  | .missingOwner _ => "hidden-range"
  | .unknownRegclass _ => "regclass-input"
  | .parameter _ => "input-position"
  | .relationFork => "relation-size-overload"
  | .arrayInput => "array-input"
  | .arrayDegree _ => "array-width"
  | .recordDegree .. => "result-width"
  | .offset .. => "offset-overload"

def Issue.detail : Issue → String
  | .absentColumn field => s!"Column '{field}' does not exist"
  | .ambiguousColumn field => s!"Column reference '{field}' is ambiguous"
  | .missingOwner owner => s!"No accessible range named '{owner}'"
  | .unknownRegclass n => s!"Relation '{n}' does not exist"
  | .parameter n => s!"No SQL function parameter ${n}"
  | .relationFork => "pg_relation_size has no implicit integer-to-text conversion for its fork name"
  | .arrayInput => "Malformed text array literal"
  | .arrayDegree n => s!"ARRAY subquery returns {n} columns instead of one"
  | .recordDegree n expected => s!"Final projection has {n} columns for {expected} output arguments"
  | .offset .. => "No matching network address or WAL position operator"

private def columnIssue? (r : Routine) (current outer : List Binding) (owner : Option Name)
    (field : Name) : Option Issue := do
  let scope := current ++ outer
  guard (ordinary field && scope.all (·.complete) &&
    !(allArgs r).any (fun arg => arg.name == some field))
  match owner with
  | some name =>
    guard (exactIdentifier name && r.name != name &&
      !(allArgs r).any (fun arg => arg.name == some name))
    match scope.filter (·.owner == name) with
    | [] => return .missingOwner name
    | [source] =>
      -- A qualified reference to a missing attribute also tries
      -- functional notation and a one-argument type conversion.
      guard ((source.columns.lookup field).isNone &&
        !SQLean.InitialCatalog.routineNames.contains field &&
        !SQLean.InitialCatalog.catalogNames.contains field && r.name != field)
      return .absentColumn field
    | _ => none
  | none =>
    if (current.filterMap (fun src => src.columns.lookup field)).length > 1 then
      return .ambiguousColumn field
    guard (scope.all (fun src => src.owner != field && (src.columns.lookup field).isNone))
    return .absentColumn field

private def issueScope? (params : List ScalarType) (outer : List Binding)
    (src : Advanced.From) : Option (List Binding) := do
  let inferArg := expression? 64 params [] []
  match src with
  | .join .cross left right .none
  | .join .cross left right .comma =>
    guard ((left matches .table ..) && (right matches .table ..))
    let [a] ← source? inferArg left | none
    let [b] ← source? inferArg right | none
    guard (a.owner != b.owner)
    return [a,b]
  | _ =>
    guard (outer.isEmpty || (src matches .table ..))
    source? inferArg src

/-- Inspect the failed operation after both operands are known. Other
binary operators cannot be refuted from this finite overload projection. -/
private def offsetIssue? (op : BinOp) (left right : ScalarType) : Option Issue := do
  let add ← match op with | .add => some true | .sub => some false | _ => none
  let a ← Offset.type? left
  let b ← Offset.type? right
  if ok : (a.fixed || b.fixed) = true ∧ Offset.miss add a b = true then
    return .offset add a b ok.1 ok.2
  else none

/-- Only a syntactically complete cast of a string constant invokes
the array or regclass input function at this stage. -/
private def inputIssue? (value : String) : Advanced.TypeName → Option Issue
  | .named ns "regclass" => do
    guard (ns.all (· == "pg_catalog") && simpleRelation value &&
      !SQLean.InitialCatalog.relationNames.contains value)
    return .unknownRegclass value
  | .array .text => do
    guard (LiteralInput.classify (.array .text) value == .refused "22P02")
    return .arrayInput
  | _ => none

/- Resolve FROM before targets, targets before WHERE, and WHERE before
ORDER BY. Each preceding sibling must be typed, and no missing attribute
of a partial catalog descriptor is treated as an absent column. -/
mutual
  private def exprIssue? : Nat → Routine → Signature → List Binding → List Binding →
      Advanced.Expr → Option Issue
    | 0, _, _, _, _, _ => none
    | fuel+1, r, s, current, outer, e => do
      let inferArg := expression? 64 s.inputs current outer
      let visit := exprIssue? fuel r s current outer
      match e with
      | .column owner field none => columnIssue? r current outer owner field
      | .parameter (.numbered n) =>
        guard (s.inputs.length < n && n ≤ 2147483647)
        return .parameter n
      | .cast (.literal (.text value)) ⟨target,[]⟩ => inputIssue? value target
      | .binary op x y =>
        guard (op matches .eq | .and | .add | .sub)
        if let some issue := visit x then return issue
        let left ← inferArg x
        if op == .and then guard (left == .bool)
        if let some issue := visit y then return issue
        offsetIssue? op left (← inferArg y)
      | .call path [first,second] =>
        guard ((← builtinName path) == "pg_relation_size" &&
          (← inferArg first) == .catalogAtom .regclass && (← inferArg second) == .int32)
        return .relationFork
      | .call path [x,y,.cast (.literal (.text value)) ⟨.array .text,[]⟩] =>
        guard (["xpath","xpath_exists"].contains (← builtinName path) &&
          (← inferArg x) == .text && (← inferArg y) == .catalogAtom .xml)
        inputIssue? value (.array .text)
      | .scalarQuery q => queryIssue? fuel r s (current ++ outer) q
      | .arrayQuery q =>
        let ts ← query? 64 s.inputs (current ++ outer) q
        guard (1 < ts.length)
        return .arrayDegree ts.length
      | _ => none

  private def queryIssue? : Nat → Routine → Signature → List Binding → Advanced.Query → Option Issue
    | 0, _, _, _, _ => none
    | fuel+1, r, s, outer, q => do
      let ⟨.select ⟨[.expression target alias],some src,predicate,[],none,false,[]⟩,[],false,
          order,none,none,[],false⟩ := q | none
      let current ← issueScope? s.inputs outer src
      guard (alias.all exactIdentifier && current.all fun a => !outer.any (·.owner == a.owner))
      let inferArg := expression? 64 s.inputs current outer
      let visit := exprIssue? fuel r s current outer
      if let some issue := visit target then return issue
      discard (inferArg target)
      if let some p := predicate then
        if let some issue := visit p then return issue
        guard ((← inferArg p) == .bool)
      let [key] := order | none
      let .column none field none := key.expr | none
      let .column _ label none := target | none
      guard ((key.direction matches .basic _) && alias.getD label != field)
      columnIssue? r current outer none field
end

private def firstIssue? (r : Routine) (s : Signature) : Option Issue := do
  match r.body with
  | .directReturn e => exprIssue? 32 r s [] [] e
  | .atomic [.query q] none =>
    if let some issue := queryIssue? 32 r s [] q then return issue
    -- A multi-column star expansion cannot be a single composite
    -- expression. Check its width against the declared record fields.
    let ⟨.select ⟨[.all none none],some (.rangeFunction ..),none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | none
    let actual ← query? 64 s.inputs [] q
    guard (1 < s.outColumns.length && 1 < actual.length && actual.length != s.outColumns.length)
    return .recordDegree actual.length s.outColumns.length
  | _ => none

private def inferred? (s : Signature) : RoutineBody → Option (List ScalarType)
  | .directReturn e => do return [← expression? 64 s.inputs [] [] e]
  | .atomic [.query q] none =>
    match query? 64 s.inputs [] q with
    | some result => some result
    | none => namedPredicate? s q >>= query? 64 s.inputs []
  | _ => none

private theorem BodyValid.inferred (h : BodyValid s body) : inferred? s body = some s.results := by
  cases h with
  | direct typed result => simp [inferred?,typed,result]
  | atomic typed => simp [inferred?,typed]
  | named unbound bound typed => simp [inferred?,unbound,bound,typed]

structure Rejection (r : Routine) where
  signature : Signature
  selected : signature? r = some signature
  positional : (inputArgs r).all (·.name.isNone) = true
  access : bodyAccessSupported r = true
  issue : Issue
  reason : firstIssue? r signature = some issue
  rejected : inferred? signature r.body ≠ some signature.results

theorem Rejection.refutes (p : Rejection r) : ¬ BodyValid p.signature r.body := by
  intro valid
  exact p.rejected valid.inferred

theorem Rejection.excludesCertificate (p : Rejection r) : ¬ Nonempty (Certificate r) := by
  rintro ⟨c⟩
  have unique : c.signature = p.signature := Option.some.inj (c.resolved.symm.trans p.selected)
  exact p.refutes (unique ▸ c.body)

def refute? (r : Routine) : Option (Rejection r) := do
  match sel : signature? r with
  | none => none
  | some s =>
    if ok : (inputArgs r).all (·.name.isNone) = true ∧ bodyAccessSupported r = true then
      match issue : firstIssue? r s with
      | none => none
      | some e =>
        if miss : inferred? s r.body ≠ some s.results then
          return ⟨s,sel,ok.1,ok.2,e,issue,miss⟩
        else none
    else none

end SQLean.RoutineContract.CatalogSQL
