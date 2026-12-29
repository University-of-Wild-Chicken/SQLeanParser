import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.DeclaredRange
import SQLean.RoutineContract.Checker
import SQLean.InitialCatalog.SystemRelations

/-! A polymorphic SQL function in a table-backed SELECT. The input
SELECT gives the arguments their real column types, including nullability
and collation. No sample row or caller-provided type vector is required. -/
namespace SQLean.RoutineContract.TableCalls
open Advanced SelectContract
open Lean (Json toJson)

structure Plan where
  before : List Advanced.SelectItem
  after : List Advanced.SelectItem
  args : List Advanced.Expr
  title : Name
  table : Name
  source : Advanced.From
  order : List Advanced.OrderBy

private def field : Advanced.SelectItem → Bool
  | .expression (.column qualifier n schema) label =>
    exactIdentifier n && qualifier.all exactIdentifier && schema.all exactIdentifier && label.all exactIdentifier
  | _ => false

/-- Bare strings and NULL acquire text in a stand-alone target. They
stay out of this translation since a function may instead coerce them. -/
private def operand : Advanced.Expr → Bool
  | .column q n s => exactIdentifier n && q.all exactIdentifier && s.all exactIdentifier
  | .literal (.int n) => n ≤ 2147483647
  | .literal (.bool _) => true
  | .binary _ x y => operand x && operand y
  | _ => false

def plan? (r : Routine) (q : Advanced.Query) : Option Plan := do
  let .select s := q.body | none
  let some src@(.table t alias [] schema) := s.source | none
  guard (q == {body := .select {items := s.items,source := s.source},orderBy := q.orderBy} &&
    s.items.length ≤ 1664 && exactIdentifier t && alias.all exactIdentifier &&
    schema.all (fun n => n == "public" || n == "pg_catalog"))
  let before := s.items.takeWhile field
  let .expression (.call path args) label :: rest := s.items.drop before.length | none
  guard ((path == [r.name] || path == ["public",r.name]) && label.all exactIdentifier &&
    rest.all field && !args.isEmpty && args.length ≤ 100 && args.all operand &&
    args.any (fun e => e matches .column ..) && before.length + rest.length + args.length ≤ 1664)
  return ⟨before,rest,args,label.getD r.name,t,src,q.orderBy⟩

def Plan.inputs (p : Plan) : Advanced.Query :=
  {body := .select {source := some p.source,items := p.args.map (fun e => .expression e none) ++ p.before ++ p.after}}

variable {p : Plan} {r : Routine} {profile : Profile} {catalog : Catalog}

inductive Read (profile : Profile) (catalog : Catalog) (p : Plan) : List OutputColumn → Prop where
  | ordinary (h : SelectValid profile catalog [] p.inputs output) : Read profile catalog p output
  | stock (empty : catalog = []) (builtin : profile = .basicV37)
      (found : InitialCatalog.SystemRelations.check? p.inputs = some output) :
      Read profile catalog p output

structure Row (profile : Profile) (catalog : Catalog) (p : Plan) where
  cols : List OutputColumn
  source : Read profile catalog p cols
  width : cols.length = p.args.length + p.before.length + p.after.length

def row? (profile : Profile) (catalog : Catalog) (p : Plan) : Option (Row profile catalog p) := do
  if empty : catalog = [] then
    if builtin : profile = .basicV37 then
      match found : InitialCatalog.SystemRelations.check? p.inputs with
      | some cols =>
        if size : cols.length = p.args.length + p.before.length + p.after.length then
          return ⟨cols,.stock empty builtin found,size⟩
        none
      | none => none
    else none
  else
    guard (catalog.all fun t => t.schema.getD "public" == "public" &&
      !InitialCatalog.SystemRelations.descriptors.any (·.name == t.name))
    let c ← (SelectContract.checkQuery profile catalog [] p.inputs).toOption
    if size : c.output.length = p.args.length + p.before.length + p.after.length then
      return ⟨c.output,.ordinary c.valid,size⟩
    none

def Row.actuals (row : Row profile catalog p) := row.cols.take p.args.length
def Row.types (row : Row profile catalog p) := row.actuals.map (·.type.base.unmodified)
def Row.vector (row : Row profile catalog p) := row.types.map some

theorem Row.arity (row : Row profile catalog p) : row.vector.length = p.args.length := by
  simp [vector,types,actuals,row.width] <;> omega

def Row.output (row : Row profile catalog p) (col : OutputColumn) :=
  let rest := row.cols.drop p.args.length
  rest.take p.before.length ++ col :: rest.drop p.before.length

theorem Row.position (row : Row profile catalog p) (c : OutputColumn) :
    (row.output c)[p.before.length]? = some c := by
  have len : (row.cols.drop p.args.length |>.take p.before.length).length = p.before.length := by
    simp [row.width] <;> omega
  unfold output
  rw [List.getElem?_append_right (by simp [len])]
  simp [len]

def Row.result? (row : Row profile catalog p) (col : OutputColumn) : Option OutputColumn := do
  let input ← CollationDerivation.mergeList (row.actuals.map fun c => .stored c.collation)
  guard input.determinate
  return {col with name := p.title, collation := (col.type.base.collationResult input).identity}

variable {row : Row profile catalog p}

structure Specialized (r : Routine) (row : Row profile catalog p) where
  binding : UnknownArguments.Assignment r
  actual : binding.raw = row.vector
  exactTypes : (inputArgs r).mapM (UnknownArguments.resolve? binding.simple binding.common) = some row.types
  concrete : Routine
  invoked : invocationRoutine r (some row.types) (arrayPolymorphic r) = .ok concrete
  declared : OutputColumn
  scalar : DeclaredRange.result? concrete = some [declared]
  result : OutputColumn
  derived : row.result? declared = some result

def specialize? (r : Routine) (row : Row profile catalog p) : Option (Specialized r row) := do
  let a ← UnknownArguments.assign? r row.vector
  if ok : a.raw = row.vector ∧
      (inputArgs r).mapM (UnknownArguments.resolve? a.simple a.common) = some row.types then
    match invoked : invocationRoutine r (some row.types) (arrayPolymorphic r) with
    | .ok concrete =>
      match scalar : DeclaredRange.result? concrete with
      | some [declared] =>
        match derived : row.result? declared with
        | some col => return ⟨a,ok.1,ok.2,concrete,invoked,declared,scalar,col,derived⟩
        | none => none
      | _ => none
    | .error _ => none
  none

theorem Specialized.unique (a b : Specialized r row) : a.result = b.result := by
  have routine := Except.ok.inj (a.invoked.symm.trans b.invoked)
  have fields := a.scalar
  rw [routine,b.scalar] at fields
  have col : b.declared = a.declared := by simpa using fields
  have result := b.derived
  rw [col,a.derived] at result
  exact Option.some.inj result

/-- ORDER BY positions count the original targets. A repeated output
label may refer to equal expressions, so ambiguity stays undecided. -/
def order? (output : List OutputColumn) : List Advanced.OrderBy → Option (Except String (List Nat))
  | [] => some (.ok [])
  | k :: ks => do
    guard (k.direction matches .basic _)
    let i ← match sortSyntax k.expr with
      | .integer n => pure n.toNat
      | .expression => do
        let .column none name none := k.expr | none
        let [(_,i)] := output.zipIdx.filter (fun x => x.1.name == name) | none
        pure (i+1)
      | _ => none
    if i == 0 then return .error "42P10"
    let some col := output[i-1]? | return .error "42P10"
    guard col.type.base.orderable
    return (← order? output ks).map (i :: ·)

def caller (ts : List ScalarType) : PLpgSQL.Caller := {routineInvocationTypes := some ts}

/-- An input with the pg_catalog anyarray pseudo-OID has no element
OID. An anyelement result fails during generic type consistency.
An identity SQL function returning anyarray instead reaches scalar
inlining, where the unresolved pseudo-result is illegal. -/
def pseudo? (r : Routine) (p : Plan) : Option String := do
  guard (p.order.isEmpty && r.properties.isEmpty && (outputArgs r).isEmpty)
  let [a] := inputArgs r | none
  let .scalar result := r.result | none
  guard (polyType? a.type == some ⟨false,.array⟩)
  match polyType? result with
  | some ⟨false,.element⟩ => return "42804"
  | some ⟨false,.array⟩ =>
    let .quoted [.query q] := r.body | none
    let .select s := q.body | none
    let [.expression expr _] := s.items | none
    guard (q == {body := .select {items := s.items}})
    guard (show Bool from match expr with
      | .column none n none => some n == a.name
      | .parameter (.numbered 1) => true
      | _ => false)
    return "42P13"
  | _ => none

inductive Outcome (r : Routine) (row : Row profile catalog p) where
  | arity (mismatch : p.args.length ≠ (inputArgs r).length)
  | pseudo (system : catalog = []) (seen : row.types = [.catalogAtom .anyarray])
      (code : String) (failure : pseudo? r p = some code)
  | conflict (refused : UnknownArguments.Conflict r row.vector)
  | ordering (spec : Specialized r row) (code : String)
      (bad : order? (row.output spec.result) p.order = some (.error code))
  | valid (spec : Specialized r row) (keys : List Nat)
      (sorted : order? (row.output spec.result) p.order = some (.ok keys))
      (body : Certificate profile catalog r (caller row.types))

def evaluate? (r : Routine) (row : Row profile catalog p) : Option (Outcome r row) := do
  if mismatch : p.args.length ≠ (inputArgs r).length then return .arity mismatch
  if sys : catalog = [] ∧ row.types = [.catalogAtom .anyarray] then
    match failure : pseudo? r p with
    | some code => return .pseudo sys.1 sys.2 code failure
    | none => none
  guard (row.types.all UnknownArguments.elementTypes.contains)
  if let some refused := UnknownArguments.conflict? r row.vector then return .conflict refused
  let spec ← specialize? r row
  match sorted : order? (row.output spec.result) p.order with
  | some (.error code) => return .ordering spec code sorted
  | some (.ok keys) =>
    let proof ← (RoutineContract.check profile catalog r 1024 (caller row.types)).toOption
    return .valid spec keys sorted proof.down
  | none => none

structure Checked (profile : Profile) (catalog : Catalog) (r : Routine) (doc : Json) (source : String) where
  registry : SearchPath.Installation r doc
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  query : Advanced.Query
  parsed : Advanced.parse source = .ok (.query query)
  plan : Plan
  shape : plan? r query = some plan
  row : Row profile catalog plan
  decision : Outcome r row

def check? (profile : Profile) (catalog : Catalog) (r : Routine) (doc : Json) (source : String) :
    Option (Checked profile catalog r doc source) := do
  let fields ← doc.getObj?.toOption
  guard (fields.toList.all (fun x => ["tables","collations","routineRegistry","routineNamedCall"].contains x.1) &&
    fields.contains "tables" && fields.contains "routineRegistry" &&
    fields.get? "routineNamedCall" == some (toJson source) && r.body.sql?.isSome &&
    (r.result matches .scalar _) && !anonymousSqlRecord r && r.defaults.isEmpty &&
    !PositionalArguments.variadic r && hasPolySignature r && polyResultDeducible r &&
    catalog.all (·.name != r.name))
  match parsed : Advanced.parse source with
  | .ok (.query query) =>
    match shape : plan? r query with
    | some plan =>
      let registry ← SearchPath.installation? r doc
      let original ← (PostgresGrammar.parse source).toOption
      if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
        let row ← row? profile catalog plan
        return ⟨registry,original,raw,query,parsed,plan,shape,row,← evaluate? r row⟩
      none
    | none => none
  | _ => none

def Outcome.issue : Outcome r row → Option String
  | .arity .. | .conflict .. => some "42883"
  | .pseudo _ _ code _ | .ordering _ code _ => some code
  | .valid .. => none

theorem Outcome.accepted (d : Outcome r row) (ok : d.issue = none) :
    Certificate profile catalog r (caller row.types) ∧
    ∃ (s : Specialized r row) (ks : List Nat), order? (row.output s.result) p.order = some (.ok ks) := by
  cases d with
  | valid spec keys sorted checked => exact ⟨checked,spec,keys,sorted⟩
  | _ => simp [issue] at ok

def column (c : OutputColumn) : Json :=
  Json.mkObj [("name",toJson c.name),("type",toJson (UnknownArguments.label c.type.base.unmodified)),
    ("collation",toJson (c.collation.map CollationId.label))]

def Outcome.fields : Outcome r row → List (String × Json)
  | .arity .. => [("stage",toJson "arity")]
  | .conflict .. => [("stage",toJson "argument-types")]
  | .pseudo _ _ code _ => [("stage",toJson (if code == "42804" then "element-type" else "inlining"))]
  | .ordering .. => [("stage",toJson "order")]
  | .valid spec keys _ _ => [("stage",toJson "body"),("sortPositions",toJson keys),
      ("columns",toJson ((row.output spec.result).map column))]

def Checked.report (c : Checked profile catalog r doc source) : Json :=
  Json.mkObj ([("schema",toJson "public"),("name",toJson r.name),("table",toJson c.plan.table),
    ("targetPosition",toJson (c.plan.before.length + 1)),
    ("arguments",toJson (c.row.actuals.map column))] ++ c.decision.fields)

def conditions := [
  "The singleton public registry, supplied ordinary tables and collation identities are complete. The stock pg_catalog precedes public. An empty table list uses the PostgreSQL 16.15 system descriptors.",
  "The SQL handler and stock planner can inspect the body. Assume sufficient privileges and no additional casts, operators, hooks or temporary objects. Data values, row counts, execution effects and locale-specific ordering remain external."]

end SQLean.RoutineContract.TableCalls
