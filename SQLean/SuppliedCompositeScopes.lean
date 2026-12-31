import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson
import SQLean.AggregateContract.Checker
import SQLean.SystemAttributeContract.Spec
import SQLean.InitialCatalog.Query

/-! Composite values in SELECT scopes. A named table row retains the
catalog identity of its base relation. A join alias hides both children
and produces an anonymous record. LATERAL controls which siblings may
supply names to a nested query, independently of lexical outer levels. -/
namespace SQLean.SuppliedCompositeScopes
open Advanced SelectContract
open SystemAttributeContract (Field)

abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev S := SelectContract.Scope
abbrev Col := SelectContract.OutputColumn
abbrev Scopes := List S
abbrev Subquery := Scopes → Q → Option (List Field)

def profileName := "sqlean-pg16-supplied-composite-scopes-v0.1"
def conditions := [
  "The supplied public tables are the ordinary visible relations and supply their named composite types. Table aliases preserve type identity. Join aliases have anonymous record type.",
  "The stock PostgreSQL 16.15 scalar signatures, comparison operators, casts, aggregate functions and sampling handlers are unchanged. Query analysis does not establish cardinality or execution success."]

private def ident (n : Name) := !n.isEmpty && n.utf8ByteSize ≤ 63
private def ordinary (t : ScalarType) := t != .catalogAtom .anonymousRecord
private def integral : ScalarType → Bool
  | .int32 | .int64 | .smallInt => true
  | _ => false

private def rename (name : Name) : Field → Field
  | .regular c => .regular {c with name}
  | .composite s t _ n => .composite s t name n
  | .system t _ a ty n => .system t name a ty n

private def nullable : Field → Field
  | .regular c => .regular {c with type := {c.type with nullable := true}}
  | .composite s t n _ => .composite s t n true
  | .system t n a ty _ => .system t n a ty true

private def regular : Field → Option Col
  | .regular c => some c
  | _ => none

private def make (name : Name) (ty : ScalarType) (n : Bool := false) : Field :=
  .regular {name,type := ⟨ty,n⟩}

/-- Once a qualifier is found in a level it hides any qualifier further
out, even if the requested field is absent. An ambiguous match fails. -/
private def field? (qual : Option Name) (name : Name) : Scopes → Option Col
  | [] => none
  | s :: rest => do
    guard (ident name && qual.all ident && (SystemAttributeContract.attribute? name).isNone)
    if let some q := qual then
      if (s.matchingRelations q).isEmpty then return ← field? qual name rest
    match (s.columns qual).filter (·.name == name) with
    | [c] => return c
    | [] => guard qual.isNone; field? qual name rest
    | _ => none

private def relation? (name : Name) : Scopes → Option RelationNamespace
  | [] => none
  | s :: rest =>
    match s.matchingRelations name with
    | [] => relation? name rest
    | [r] => some r
    | _ => none

/-- Ordinary unqualified field lookup precedes the whole-row fallback.
The explicit star in a cast requests a relation even if its name is also
a field name. Function ranges are excluded from the fallback. -/
def whole? (ss : Scopes) (name : Name) (star := false) : Option Field := do
  guard (ident name && (SystemAttributeContract.attribute? name).isNone)
  unless star do guard (!ss.any fun s => s.output.any (·.name == name))
  let r ← relation? name ss
  match r.origin with
  | .base t => return .composite (t.schema.getD "public") t.name name r.nullable
  | .derived => return make name (.catalogAtom .anonymousRecord) r.nullable
  | _ => none

private def singleton (scope : S) (e : E) : Option Col := do
  let .ok r := checkStoredItems 512 .basicV37 scope [.expression e none] | none
  guard r.uses.isEmpty
  let [col] := r.output | none
  return col

private def columnAt (i : Nat) : E := .column (some "args") ("v" ++ toString i)

private def operands (xs : List Col) : S :=
  SelectContract.Scope.ofOutput "args" (xs.zipIdx.map fun (c,i) => {c with name := "v" ++ toString i})

private def rowCast (ss : Scopes) (name : Name) (ns : Option Name) (ty : Name) : Option Field := do
  let some (.composite schema base _ n) := whole? ss name true | none
  guard (ns.getD "public" == schema && ty == base && ident ty &&
    (ns.isSome || !InitialCatalog.catalogNames.contains ty))
  return .composite schema base name n

private def sameRow (a b : Field) : Bool :=
  match a,b with
  | .composite s t _ _,.composite s' t' _ _ => s == s' && t == t'
  | _,_ => false

/-- Only known typed scalar operands enter the ordinary operator checker.
An unknown string or a NULL literal would need the original context to
choose its coercion, so neither is materialised as a synthetic field. -/
private def expr? (read : Subquery) (ss : Scopes) : Nat → E → Option Field
  | 0,_ => none
  | k+1,e => do
    let recE := expr? read ss k
    match e with
    | .literal (.int _) | .literal (.bool _) | .decimal _ => return .regular (← singleton .empty e)
    | .column q n none =>
      if let some c := field? q n ss then return .regular c
      guard q.isNone
      whole? ss n
    | .cast (.pgScalar (.recordStar [r]) []) ⟨.named schema name,[]⟩ => rowCast ss r schema name
    | .cast (.column none r none) ⟨.text,[]⟩ =>
      let row ← whole? ss r
      match row with
      | .composite _ _ _ n => return make r .text n
      | .regular c => return make r .text c.type.nullable
      | _ => none
    | .coalesce [.column none r none] => return rename "coalesce" (← whole? ss r)
    | .isNull x _ =>
      let _ ← recE x
      return make "?column?" .bool
    | .cast x@(.isNull ..) ⟨.int,[]⟩ =>
      let _ ← recE x
      return make (outputLabel e).2 .int32
    | .call path [x] =>
      guard (builtinName path == some "length")
      let c ← regular (← recE x)
      guard (c.type.base == .text)
      return make "length" .int32 c.type.nullable
    | .binary op left right =>
      let a ← regular (← recE left)
      let b ← regular (← recE right)
      guard (ordinary a.type.base && ordinary b.type.base)
      return .regular (← singleton (operands [a,b]) (.binary op (columnAt 0) (columnAt 1)))
    | .array es =>
      guard (!es.isEmpty)
      let cols ← es.mapM fun x => do regular (← recE x)
      guard (cols.all fun c => integral c.type.base)
      return .regular (← singleton (operands cols) (.array ((List.range es.length).map columnAt)))
    | .scalarQuery q =>
      let [col] ← read ss q | none
      return nullable col
    | .exists q =>
      let _ ← read ss q
      return make "exists" .bool
    | .inQuery (.pgScalar (.recordStar [r]) []) q =>
      let a ← whole? ss r true
      let [b] ← read ss q | none
      guard (sameRow a b)
      return make "?column?" .bool true
    | .inQuery (.column none r none) q =>
      -- A column wins over a relation alias, including in the outer scope.
      let a ← recE (.column none r none)
      let [b] ← read ss q | none
      unless sameRow a b do
        let x ← regular a
        let y ← regular b
        guard (integral x.type.base && integral y.type.base &&
          (equalityOverload (.known x.type) (.known y.type)).isSome)
      return make "?column?" .bool true
    | .inQuery (.row xs) q =>
      let left ← xs.mapM fun x => do regular (← recE x)
      let right ← (← read ss q).mapM regular
      guard (left.length == right.length && left.length > 1 &&
        (left ++ right).all fun c => integral c.type.base)
      return make "?column?" .bool true
    | _ => none

private def predicate (read : Subquery) (ss : Scopes) : Option E → Bool
  | none => true
  | some e => ((expr? read ss 128 e).bind regular).any (·.type.base == .bool)

/-- A named row projected by a derived source is retained as an opaque
result. Only star expansion may consume that source. No scalar lookup
can observe a stand-in type for such a field. -/
structure Input where
  scope : S
  nominal : Option (List Field) := none

private def derived (name : Name) (labels : List Name) (fields : List Field) : Option Input := do
  guard (ident name && labels.all ident && labels.length ≤ fields.length)
  if let some cols := fields.mapM regular then
    return ⟨SelectContract.Scope.ofOutput name (renameOutput labels cols),none⟩
  let renamed := fields.zipIdx.map fun (f,i) => (labels[i]?.map (rename · f)).getD f
  return ⟨SelectContract.Scope.ofOutput name [],some renamed⟩

private def usingKey (kind : JoinKind) (l r : S) (key : Name) : Option S := do
  let [a] := l.output.filter (·.name == key) | none
  let [b] := r.output.filter (·.name == key) | none
  guard (ident key && integral a.type.base && integral b.type.base)
  guard (equalityOverload (.known a.type) (.known b.type)).isSome
  let base ← conditionalBase [.known a.type,.known b.type]
  guard (integral base)
  let col : Col := ⟨key,⟨base,mergedKeyNullable kind a.type b.type⟩,none⟩
  return mergedJoinScope kind l r [key] [col]

private def join? (read : Subquery) (kind : JoinKind) (l r : Input) (condn : Advanced.JoinCondition) :
    Option Input := do
  guard l.nominal.isNone
  let both := joinScope kind l.scope r.scope
  if let some fields := r.nominal then
    guard ((kind == .cross && (condn == .none || condn == .comma)) ||
      (kind == .left && condn == .on (.literal (.bool true))))
    let right := if kind == .left then fields.map nullable else fields
    return ⟨both,some ((l.scope.starColumns none).map Field.regular ++ right)⟩
  match condn with
  | .none | .comma => guard (kind == .cross)
  | .on e => guard (kind != .cross && predicate read [l.scope ++ r.scope] (some e))
  | .using [key] => guard (kind != .cross); return ⟨← usingKey kind l.scope r.scope key,none⟩
  | _ => none
  return ⟨both,none⟩

private def prior (s : S) (outer : Scopes) : Scopes := if s.relations.isEmpty then outer else s :: outer

private def function? (read : Subquery) (ss : Scopes) (path : List Name) (arg : E)
    (alias : Option Name) (labels : List Name) : Option Input := do
  let fn ← builtinName path
  let name := alias.getD fn
  guard (ident name && labels.length ≤ 1 && labels.all ident)
  let c ← regular (← expr? read ss 128 arg)
  let output ← match fn,c.type.base with
    | "length",.text => some (make name .int32 c.type.nullable)
    | "unnest",.array t => if integral t then some (make name t true) else none
    | _,_ => none
  let col ← regular output
  return ⟨SelectContract.Scope.ofFunction name alias.isSome (renameOutput labels [col]),none⟩

private def sample (read : Subquery) (outer : Scopes) (method : List Name) (arg : E) : Bool :=
  (builtinName method).any (fun n => n == "system" || n == "bernoulli") &&
  ((expr? read outer 128 arg).bind regular).any (fun c => integral c.type.base)

private def rightPrior (kind : JoinKind) (before l : S) :=
  if kind == .right || kind == .full then SelectContract.Scope.empty else before ++ l

private def joinAlias (input : Input) (name : Name) (labels : List Name) : Option Input := do
  guard input.nominal.isNone
  derived name labels ((input.scope.starColumns none).map Field.regular)

private def derivedOuter (before : S) (outer : Scopes) (lat : Bool) :=
  if lat then prior before outer else outer

/-- The left sibling space is not a lexical parent. A derived table sees
it only under LATERAL, while a function argument sees it implicitly. JOIN
ON uses just its two operands here, never previous comma siblings. -/
inductive SourceIn (ts : Catalog) (read : Subquery) (outer : Scopes) :
    S → Option Advanced.From → Input → Prop where
  | empty : SourceIn ts read outer before none ⟨.empty,none⟩
  | table (valid : SourceValid .basicV37 ts [] [] (some (.table n a names ns)) s []) :
      SourceIn ts read outer before (some (.table n a names ns)) ⟨s,none⟩
  | sampleTable (valid : SourceValid .basicV37 ts [] [] (some (.table n a names ns)) s [])
      (arg : sample read outer method e = true) :
      SourceIn ts read outer before
        (some (.decorated (.table n a names ns) (.sample method false) [e])) ⟨s,none⟩
  | sub (child : read (derivedOuter before outer lat) q = some fields)
      (names : derived alias labels fields = some r) :
      SourceIn ts read outer before (some (.derived q alias labels lat)) r
  | fn (checked : function? read (prior before outer) path arg alias labels = some r) :
      SourceIn ts read outer before
        (some (.rangeFunction (.call path [arg]) alias labels lat false)) r
  | joined (left : SourceIn ts read outer before (some l) a)
      (right : SourceIn ts read outer (rightPrior kind before a.scope) (some r) b)
      (legal : (kind == .right || kind == .full) = true → outer = [])
      (distinct : JoinAliasesDistinct a.scope b.scope)
      (rule : join? read kind a b test = some result) :
      SourceIn ts read outer before (some (.join kind l r test)) result
  | alias (inside : SourceIn ts read outer before (some (.join kind l r test)) a)
      (renamed : joinAlias a name labels = some result) :
      SourceIn ts read outer before (some (.decorated (.join kind l r test) (.alias name labels) [])) result

theorem SourceIn.joinNamespaces {ts read outer before l r kind test result}
    (h : SourceIn ts read outer before (some (.join kind l r test)) result) :
    ∃ a b, SourceIn ts read outer before (some l) a ∧
      SourceIn ts read outer (rightPrior kind before a.scope) (some r) b ∧
      JoinAliasesDistinct a.scope b.scope := by
  cases h with
  | joined left right _ distinct _ => exact ⟨_,_,left,right,distinct⟩

set_option maxHeartbeats 1200000 in
private def source? (ts : Catalog) (read : Subquery) (outer : Scopes) :
    Nat → (before : S) → (src : Option Advanced.From) → Option {r // SourceIn ts read outer before src r}
  | 0,_,_ => none
  | k+1,before,src => do
    let sub := source? ts read outer k
    match shape : src with
    | none => return ⟨_,shape.symm ▸ SourceIn.empty⟩
    | some (.table n a names ns) =>
      let .ok t := checkSource 512 .basicV37 ts [] [] (some (.table n a names ns)) | none
      guard (SystemAttributeContract.namesBounded t.scope)
      if ok : t.uses = [] then return ⟨⟨t.scope,none⟩,shape.symm ▸ SourceIn.table (ok ▸ t.valid)⟩
      none
    | some (.decorated (.table n a names ns) (.sample method false) [e]) =>
      let .ok t := checkSource 512 .basicV37 ts [] [] (some (.table n a names ns)) | none
      guard (SystemAttributeContract.namesBounded t.scope)
      if h : t.uses = [] ∧ sample read outer method e = true then
        return ⟨⟨t.scope,none⟩,shape.symm ▸ SourceIn.sampleTable (h.1 ▸ t.valid) h.2⟩
      none
    | some (.derived q alias labels lat) =>
      let some ⟨fields,h⟩ := (read (derivedOuter before outer lat) q).attach | none
      let some ⟨r,names⟩ := (derived alias labels fields).attach | none
      return ⟨r,shape.symm ▸ SourceIn.sub h names⟩
    | some (.rangeFunction (.call path [arg]) alias labels _ false) =>
      let some ⟨r,h⟩ := (function? read (prior before outer) path arg alias labels).attach | none
      return ⟨r,shape.symm ▸ SourceIn.fn h⟩
    | some (.join kind l r test) =>
      let a ← sub before (some l)
      let b ← sub (rightPrior kind before a.val.scope) (some r)
      if legal : (kind == .right || kind == .full) = true → outer = [] then
        if distinct : JoinAliasesDistinct a.val.scope b.val.scope then
          let some ⟨result,h⟩ := (join? read kind a.val b.val test).attach | none
          return ⟨result,shape.symm ▸ SourceIn.joined a.property b.property legal distinct h⟩
      none
    | some (.decorated (.join kind l r test) (.alias name labels) []) =>
      let a ← sub before (some (.join kind l r test))
      let some ⟨r,h⟩ := (joinAlias a.val name labels).attach | none
      return ⟨r,shape.symm ▸ SourceIn.alias a.property h⟩
    | _ => none

private def ordered (out : List Field) (orders : List Advanced.OrderBy) : Bool := Id.run do
  if orders.isEmpty then return true
  let some cols := out.mapM regular | return false
  return orders.all fun o => o.direction.stock && (AggregateContract.sortTarget cols o.expr).any AggregateContract.sortable

/-- COUNT(*) can share the target list with an expression over an
outer row only if neither the field nor the relationship can bind in
the counting query itself. -/
private def independent (s : S) : E → Bool
  | .countAll | .literal _ | .decimal _ => true
  | .cast (.isNull (.column none n none) _) ⟨.int,[]⟩ =>
    (s.matchingRelations n).isEmpty && !s.output.any (·.name == n)
  | _ => false

private def project (read : Subquery) (outer : Scopes) (src : Input)
    (items : List Advanced.SelectItem) (whereClause : Option E) : Option (List Field) := do
  if let some cols := src.nominal then
    guard (items == [.all none none] && whereClause.isNone)
    return cols
  let ss := src.scope :: outer
  guard (predicate read ss whereClause)
  if items == [.all none none] then
    guard (!src.scope.relations.isEmpty)
    return (src.scope.starColumns none).map Field.regular
  let counted := items.any fun item => item matches .expression .countAll _
  items.mapM fun item => do
    let .expression e label := item | none
    guard (label.all ident && (!counted || independent src.scope e))
    let f ← if e == .countAll then some (make "count" .int64) else expr? read ss 128 e
    return (label.map (rename · f)).getD f

private def staged (f : Field) : Option Col := do
  let c ← regular f
  guard c.type.base.numericRank.isSome
  return c

/-- At the top level of a VALUES row, r.* expands before the implicit
column names are assigned. A bare r instead supplies just one expression. -/
private def expanded? (ss : Scopes) (r : Name) : Option (List Field) := do
  guard (ident r)
  let rel ← relation? r ss
  let .base _ := rel.origin | none
  guard (!rel.columns.isEmpty && rel.columns.length ≤ 1664)
  return rel.columns.zipIdx.map fun (c,i) =>
    .regular {c with name := "column" ++ toString (i+1)}

inductive Rule (ts : Catalog) (read : Subquery) (outer : Scopes) : Q → List Field → Prop where
  | select (input : SourceIn ts read outer .empty src r)
      (checked : project read outer r items pred = some fields)
      (width : fields.length ≤ 1664)
      (order : ordered fields orders = true) :
      Rule ts read outer ⟨.select ⟨items,src,pred,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ fields
  | expanded (checked : expanded? outer r = some fields) :
      Rule ts read outer ⟨.values [[.pgScalar (.recordStar [r]) []]],[],false,[],none,none,[],false⟩ fields
  | values (checked : expr? read outer 128 x = some f) :
      Rule ts read outer ⟨.values [[x]],[],false,[],none,none,[],false⟩ [rename "column1" f]
  | unionAll (left : read outer l = some a) (right : read outer r = some b)
      (lhs : a.mapM staged = some xs) (rhs : b.mapM staged = some ys)
      (common : SetColumnsValid .union true (knownColumns xs) (knownColumns ys) cols) :
      Rule ts read outer ⟨.set .union true l r,[],false,[],none,none,[],false⟩ (cols.map Field.regular)
  | aggregate (checked : AggregateContract.Valid .basicV37 ts [] q cols) :
      Rule ts read outer q (cols.map Field.regular)

set_option maxHeartbeats 1200000 in
private def step (ts : Catalog) (read : Subquery) (outer : Scopes) (q : Q) :
    Option {out // Rule ts read outer q out} := do
  match shape : q with
  | ⟨.select ⟨items,src,pred,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    if items matches [.expression (.aggregate ..) _] then
      let .ok a := AggregateContract.check .basicV37 ts [] q | none
      return ⟨a.output.map Field.regular,.aggregate a.valid⟩
    let input ← source? ts read outer 128 .empty src
    let some ⟨fields,h⟩ := (project read outer input.val items pred).attach | none
    if ok : fields.length ≤ 1664 ∧ ordered fields orders = true then
      return ⟨fields,shape.symm ▸ Rule.select input.property h ok.1 ok.2⟩
    none
  | ⟨.values [[.pgScalar (.recordStar [r]) []]],[],false,[],none,none,[],false⟩ =>
    let some ⟨fields,h⟩ := (expanded? outer r).attach | none
    return ⟨fields,shape.symm ▸ Rule.expanded h⟩
  | ⟨.values [[x]],[],false,[],none,none,[],false⟩ =>
    let some ⟨f,h⟩ := (expr? read outer 128 x).attach | none
    return ⟨[rename "column1" f],shape.symm ▸ Rule.values h⟩
  | ⟨.set .union true l r,[],false,[],none,none,[],false⟩ =>
    let some ⟨a,ha⟩ := (read outer l).attach | none
    let some ⟨b,hb⟩ := (read outer r).attach | none
    let some ⟨xs,hx⟩ := (a.mapM staged).attach | none
    let some ⟨ys,hy⟩ := (b.mapM staged).attach | none
    let .ok cols := checkSetColumns 512 .union true (knownColumns xs) (knownColumns ys) | none
    return ⟨cols.val.map Field.regular,shape.symm ▸ Rule.unionAll ha hb hx hy cols.property⟩
  | _ => none

def analyze (ts : Catalog) : Nat → Subquery
  | 0 => fun _ _ => none
  | k+1 => fun ss q => (step ts (analyze ts k) ss q).map Subtype.val

theorem analyze.rule {ts k ss q cols} (ok : analyze ts (k+1) ss q = some cols) :
    Rule ts (analyze ts k) ss q cols := by
  obtain ⟨r,_,same⟩ := Option.map_eq_some_iff.mp ok
  exact same ▸ r.property

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : PLpgSQL.LocalValue.tablesOnly schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  ordinaryTables : SystemAttributeContract.ordinary tables = true
  columns : List Field
  valid : Rule tables (analyze tables 64) [] q columns

def Certificate.issue (_ : Certificate schema q) : Option Diagnostic := none

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  if supplied : PLpgSQL.LocalValue.tablesOnly schema = true then
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      if valid : SystemAttributeContract.ordinary ts = true then
        guard (ts.all fun t => t.schema.getD "public" == "public")
        let .ok env := checkEnvironment .basicV37 ts [] | none
        let result ← step ts (analyze ts 64) [] q
        return ⟨ts,supplied,decoded,env.down,valid,result.val,result.property⟩
      none
    | _ => none
  none

end SQLean.SuppliedCompositeScopes
