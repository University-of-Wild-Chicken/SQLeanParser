import SQLean.AggregateContract.Spec
import SQLean.SelectContract.Checker
import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson

/-! Aggregate SELECTs whose range items expose whole rows, system columns or
lateral bindings. Keep ON's input scope separate from the null-extended
namespace used after a join. The only uses of system attributes here are
qualified TID comparisons on ordinary physical tables. -/
namespace SQLean.SuppliedRowAggregates
open Advanced SelectContract
open AggregateContract (sortTarget sortable)

def profileName := "sqlean-pg16-supplied-row-aggregates-v0.1"

def conditions := [
  "The supplied names and types describe ordinary PostgreSQL 16.15 tables with stock system attributes. The built-in casts, collations, operators, aggregate signatures and sampling methods are unchanged.",
  "This checks query analysis and output types. Privileges, sample percentages, row counts and evaluation errors are external."]

abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev Item := Advanced.SelectItem
abbrev F := Advanced.From
abbrev Env := SelectContract.Scope
abbrev Col := OutputColumn

private def ident (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

private def field? (s : Env) (e : E) : Option Col := do
  let .column q n ns := e | none
  guard (ident n && q.all ident && ns.all ident &&
    !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n)
  let [c] := (s.columns q ns).filter (·.name == n) | none
  return c

theorem resolves_field (h : field? s (.column q n ns) = some c) : Resolves s q n c ns := by
  unfold field? at h
  simp [guard] at h
  split at h
  · split at h <;> simp_all [Resolves]
  · contradiction

/-- Qualified references in a lateral projection can be checked in the
combined scope only after ruling out a shadowing inner alias. -/
private def qualified : E → Bool
  | .column (some rel) n none => ident rel && ident n &&
      !["tableoid","ctid","xmin","xmax","cmin","cmax"].contains n
  | _ => false

private def lateralItem : Item → Bool
  | .expression (.binary op x y) alias =>
    alias.all ident && AggregateContract.numericOperation op && qualified x && qualified y
  | .expression e alias => alias.all ident && qualified e
  | _ => false

private def fromQuery (items : List Item) (src : F) : Q :=
  {body := .select {items := items,source := some src}}

private def sampled (src : F) (method : List Name) (pct : E) : Q :=
  fromQuery [.all none] (.decorated src (.sample method false) [pct])

private def percentage (parent : Env) (method : List Name) (pct : E) :=
  (builtinName method).any (["bernoulli","system"].contains ·) &&
  (field? parent pct).any (fun c => [.smallInt,.int32,.int64,.real,.doublePrecision].contains c.type.base)

/-- The percentage is typed before the sampled relation becomes visible.
Only the output of that relation is expanded by the inner star. -/
inductive Lateral (tables : Catalog) (parent : Env) : Q → List Col → Prop where
  | projected (source : SourceValid .basicV37 tables [] [] (some (.table t a cs ns)) inner [])
      (distinct : JoinAliasesDistinct parent inner) (qualifiedOnly : items.all lateralItem = true)
      (project : ItemsValidCore NoSubqueries .basicV37 [] [] (parent ++ inner) items out []) :
      Lateral tables parent (fromQuery items (.table t a cs ns)) out
  | sample (source : SourceValid .basicV37 tables [] [] (some (.table t a cs ns)) inner [])
      (parameter : percentage parent method pct = true) :
      Lateral tables parent (sampled (.table t a cs ns) method pct) inner.output

private def lateral? (tables : Catalog) (parent : Env) (q : Q) :
    Option {out // Lateral tables parent q out} := do
  match eq : q with
  | ⟨.select ⟨items,some (.table t a cs ns),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] (some (.table t a cs ns)) | none
    if clean : s.uses = [] then
      if disjoint : JoinAliasesDistinct parent s.scope then
        if qualifiedOnly : items.all lateralItem = true then
          let .ok r := checkStoredItems 1024 .basicV37 (parent ++ s.scope) items | none
          if empty : r.uses = [] then
            return ⟨r.output,by
              rw [eq]
              exact Lateral.projected (clean ▸ s.valid) disjoint qualifiedOnly (empty ▸ r.valid)⟩
    none
  | ⟨.select ⟨[.all none none],some (.decorated (.table t a cs ns) (.sample method false) [pct]),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let .ok s := checkSource 1024 .basicV37 tables [] [] (some (.table t a cs ns)) | none
    if clean : s.uses = [] then
      if param : percentage parent method pct = true then
        return ⟨s.scope.output,by rw [eq]; exact Lateral.sample (clean ▸ s.valid) param⟩
    none
  | _ => none

inductive JoinTest (s : Env) : JoinKind → Advanced.JoinCondition → Prop where
  | comma : JoinTest s .cross .comma
  | cross : JoinTest s .cross .none
  | on (kind : k ≠ .cross) (ok : PredicateValidCore NoSubqueries .basicV37 [] [] s (some e) []) :
      JoinTest s k (.on e)

private def joinTest? (s : Env) (k : JoinKind) (j : Advanced.JoinCondition) :
    Option (PLift (JoinTest s k j)) := do
  match eq : j with
  | .comma =>
    if kind : k = .cross then return ⟨eq.symm ▸ kind.symm ▸ JoinTest.comma⟩
    none
  | .none =>
    if kind : k = .cross then return ⟨eq.symm ▸ kind.symm ▸ JoinTest.cross⟩
    none
  | .on e =>
    if kind : k ≠ .cross then
      let .ok p := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] s (some e) | none
      if clean : p.val = [] then return ⟨eq.symm ▸ JoinTest.on kind (clean ▸ p.property)⟩
    none
  | _ => none

private def physical (s : Env) (q : Name) :=
  ident q && match s.matchingRelations q with
    | [r] => r.origin.isBase && r.columns.all (·.name != "ctid")
    | _ => false

private def tidComparison (s : Env) : E → Bool
  | .binary op (.column (some x) "ctid" none) (.column (some y) "ctid" none) =>
    [BinOp.eq,.ne].contains op && physical s x && physical s y
  | _ => false

inductive Source (tables : Catalog) : F → Env → Prop where
  | ordinary (source : SourceValid .basicV37 tables [] [] (some src) s []) : Source tables src s
  | lateral (source : SourceValid .basicV37 tables [] [] (some src) s [])
      (child : Lateral tables s q out) (side : k = .inner ∨ k = .left ∨ k = .cross)
      (alias : ident name = true) (separate : JoinAliasesDistinct s (.ofOutput name out))
      (test : JoinTest (s ++ .ofOutput name out) k j) :
      Source tables (.join k src (.derived q name [] true) j) (joinScope k s (.ofOutput name out))
  | tid (left : SourceValid .basicV37 tables [] [] (some a) l [])
      (right : SourceValid .basicV37 tables [] [] (some b) r [])
      (distinct : JoinAliasesDistinct l r) (kind : k ≠ .cross)
      (condition : tidComparison (l ++ r) e = true) :
      Source tables (.join k a b (.on e)) (joinScope k l r)

/- Limit the borrowed general source judgment to this fragment. In
particular an aliased join is not an ordinary physical or derived row.
Some such record expressions fail with XX000 in PostgreSQL 16.15.
The Boolean tracks whether the query actually opens a supplied table. -/
mutual
  private def roots? : Nat → F → Option Bool
    | 0,_ => none
    | _+1,.table t a cs ns => do
      guard (ident t && a.all ident && cs.all ident && ns.all ident)
      return true
    | k+1,.join _ left right _ => do
      let l ← roots? k left
      let r ← roots? k right
      return l || r
    | k+1,.derived q a cs _ => do
      guard (ident a && cs.all ident)
      queryRoots? k q
    | k+1,.decorated src (.sample ..) _ => roots? k src
    | _,_ => none

  private def queryRoots? : Nat → Q → Option Bool
    | 0,_ => none
    | k+1,q => do
      guard (q.ctes.isEmpty && !q.recursive)
      match q.body with
      | .select s => roots? k (← s.source)
      | .values _ => return false
      | .set .union true left right =>
        let l ← queryRoots? k left
        let r ← queryRoots? k right
        return l || r
      | _ => none
end

private def source? (tables : Catalog) (src : F) : Option {s // Source tables src s} := do
  if let .ok s := checkSource 1024 .basicV37 tables [] [] (some src) then
    if clean : s.uses = [] then return ⟨_,.ordinary (clean ▸ s.valid)⟩
  match eq : src with
  | .join k a (.derived q name [] true) j =>
    let .ok l := checkSource 1024 .basicV37 tables [] [] (some a) | none
    let r ← lateral? tables l.scope q
    guard (!r.val.isEmpty && r.val.length ≤ 1664)
    let test ← joinTest? (l.scope ++ .ofOutput name r.val) k j
    if ok : l.uses = [] ∧ (k = .inner ∨ k = .left ∨ k = .cross) ∧
        ident name = true ∧ JoinAliasesDistinct l.scope (.ofOutput name r.val) then
      return ⟨_,eq.symm ▸ Source.lateral (ok.1 ▸ l.valid) r.property ok.2.1 ok.2.2.1 ok.2.2.2 test.down⟩
    none
  | .join k a b (.on e) =>
    guard ((a matches .table ..) && (b matches .table ..))
    let .ok l := checkSource 1024 .basicV37 tables [] [] (some a) | none
    let .ok r := checkSource 1024 .basicV37 tables [] [] (some b) | none
    if ok : l.uses = [] ∧ r.uses = [] ∧ JoinAliasesDistinct l.scope r.scope ∧
        k ≠ .cross ∧ tidComparison (l.scope ++ r.scope) e = true then
      return ⟨_,eq.symm ▸ Source.tid (ok.1 ▸ l.valid) (ok.2.1 ▸ r.valid) ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2⟩
    none
  | _ => none

/-- Only a bound numeric column or its explicit cast can supply these
arguments. The scalar checker provides the cast and collation evidence. -/
private def input (s : Env) (e : E) :=
  (field? s (match e with | .cast x _ => x | _ => e)).any (·.type.base.numericRank.isSome)

inductive Number (s : Env) (e : E) : ScalarType → Prop where
  | typed (column : input s e = true) (checked : ExprValid [] s e (some t) [])
      (collation : ExprCollationValid .basicV37 [] s e (some t) d)
      (numeric : t.base.numericRank.isSome = true) : Number s e t.base

private def number? (s : Env) (e : E) : Option {t // Number s e t} := do
  if column : input s e = true then
    let .ok c := checkCompleteExpr 1024 .basicV37 [] s e | none
    if clean : c.uses = [] then
      match ht : c.type with
      | some t =>
        if num : t.base.numericRank.isSome = true then
          return ⟨_,.typed column (ht ▸ clean ▸ c.valid) (ht ▸ c.collationValid) num⟩
        none
      | _ => none
  none

private def count (name := "count") : Col := ⟨name,⟨.int64,false⟩,none⟩

private def rowName (s : Env) (name : Name) :=
  ident name && match s.matchingRelations name with
  | [r] => (r.origin.isBase || r.origin == .derived) && !r.columns.isEmpty
  | _ => false

private def varianceType (t : ScalarType) : ScalarType :=
  if t == .real || t == .doublePrecision then .doublePrecision else .numeric []

private def dispersion (path : List Name) : Option Name := do
  let name ← builtinName path
  guard (["variance","var_pop","var_samp","stddev","stddev_pop","stddev_samp"].contains name)
  return name

/-- COUNT(alias.*) receives a single composite value. The relation has
to resolve uniquely even when all of its columns have duplicate labels.
The result, unlike the input row of an outer join, is never NULL. -/
inductive Target (s : Env) (keys : List E) : E → Col → Prop where
  | key (member : keys.contains e = true) (field : field? s e = some c) : Target s keys e c
  | countAll : Target s keys .countAll (count)
  | countRow (binding : rowName s name = true) :
      Target s keys (.aggregate .count (.pgScalar (.recordStar [name]) []) false) (count)
  | scalar (argument : Number s arg t) (result : aggregateSignature fn t = some r) :
      Target s keys (.aggregate fn arg distinct) ⟨AggregateContract.name fn,⟨r,fn != .count⟩,none⟩
  | dispersion (function : dispersion path = some name) (argument : Number s arg t) :
      Target s keys (.call path [arg]) ⟨name,⟨varianceType t,true⟩,none⟩
  | regression (function : builtinName path = some "regr_count")
      (y : Number s a .doublePrecision) (x : Number s b .doublePrecision) :
      Target s keys (.call path [a,b]) (count "regr_count")

private def target? (s : Env) (keys : List E) (e : E) : Option {c // Target s keys e c} := do
  if member : keys.contains e = true then
    let ⟨c,h⟩ ← (field? s e).attach
    return ⟨c,.key member h⟩
  match eq : e with
  | .countAll => return ⟨_,eq.symm ▸ Target.countAll⟩
  | .aggregate .count (.pgScalar (.recordStar [name]) []) false =>
    if binding : rowName s name = true then return ⟨_,eq.symm ▸ Target.countRow binding⟩
    none
  | .aggregate fn arg _ =>
    let a ← number? s arg
    let ⟨_,signature⟩ ← (aggregateSignature fn a.val).attach
    return ⟨_,eq.symm ▸ Target.scalar a.property signature⟩
  | .call path [arg] =>
    let ⟨_,name⟩ ← (dispersion path).attach
    let a ← number? s arg
    return ⟨_,eq.symm ▸ Target.dispersion name a.property⟩
  | .call path [a,b] =>
    if name : builtinName path = some "regr_count" then
      let y ← number? s a
      let x ← number? s b
      if types : y.val = .doublePrecision ∧ x.val = .doublePrecision then
        return ⟨_,eq.symm ▸ Target.regression name (types.1 ▸ y.property) (types.2 ▸ x.property)⟩
    none
  | _ => none

inductive Targets (s : Env) (keys : List E) : List Item → List Col → Prop where
  | nil : Targets s keys [] []
  | cons (head : Target s keys e c) (name : alias.all ident = true)
      (tail : Targets s keys rest cs) :
      Targets s keys (.expression e alias :: rest) ({c with name := alias.getD c.name} :: cs)

private def targets? (s : Env) (keys : List E) :
    (items : List Item) → Option {out // Targets s keys items out}
  | [] => some ⟨[],.nil⟩
  | .expression e alias :: rest => do
    if name : alias.all ident = true then
      let head ← target? s keys e
      let tail ← targets? s keys rest
      return ⟨_,.cons head.property name tail.property⟩
    none
  | _ => none

private def sorted (keys : List E) (out : List Col) (orders : List Advanced.OrderBy) : Bool :=
  orders.all fun o => o.direction.stock && ((sortTarget out o.expr).any sortable ||
    ((o.expr matches .column (some _) _ _) && keys.contains o.expr))

inductive Grouped (tables : Catalog) : Q → List Col → Prop where
  | select (source : Source tables src s)
      (whereOK : PredicateValidCore NoSubqueries .basicV37 [] [] s predicate [])
      (grouped : keys.all (fun e => (field? s e).any sortable) = true)
      (targets : Targets s keys items out) (order : sorted keys out orders = true)
      (width : 0 < out.length ∧ out.length + keys.length + orders.length ≤ 1664) :
      Grouped tables ⟨.select ⟨items,some src,predicate,keys,none,false,[]⟩,[],false,orders,none,none,[],false⟩ out

private def grouped? (tables : Catalog) (q : Q) : Option {out // Grouped tables q out} := do
  match eq : q with
  | ⟨.select ⟨items,some src,predicate,keys,none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    guard (items.length + keys.length + orders.length ≤ 1664 && roots? 64 src == some true)
    let s ← source? tables src
    let .ok p := checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] s.val predicate | none
    if good : p.val = [] ∧ keys.all (fun e => (field? s.val e).any sortable) = true then
      let r ← targets? s.val keys items
      if h : sorted keys r.val orders = true ∧
          (0 < r.val.length ∧ r.val.length + keys.length + orders.length ≤ 1664) then
        return ⟨_,eq.symm ▸ Grouped.select s.property (good.1 ▸ p.property) good.2 r.property h.1 h.2⟩
    none
  | _ => none

private def series : E → Bool
  | .call path [.literal (.int a),.literal (.int b)] =>
    builtinName path == some "generate_series" && a ≤ 2147483647 && b ≤ 2147483647
  | _ => false

private def seriesExpression : E → Bool
  | .binary op arg (.literal (.int n)) =>
    [BinOp.add,.sub,.mul,.div,.mod].contains op && series arg && n ≤ 2147483647
  | e => series e

private def numericField (s : Env) (e : E) := (field? s e).any (·.type.base.numericRank.isSome)

private def pairQuery (src : F) (key : E) (label : Option Name) (arg : E) (alias : Option Name) : Q :=
  {body := .select {items := [.expression key label,.expression arg alias],source := some src,groupBy := [key]}}

private def membership (src : F) (x y : E) (q : Q) : Q :=
  {body := .select {items := [.all none],source := some src,whereClause := some (.inQuery (.row [x,y]) q)}}

/-- Grouping precedes set-returning projection. Each row of the grouped
subquery has the numeric key and an integer series expression. Both
comparison operands of the row-valued IN must resolve independently. -/
inductive Membership (tables : Catalog) : Q → List Col → Prop where
  | pair (outer : SourceValid .basicV37 tables [] [] (some src) left [])
      (inner : SourceValid .basicV37 tables [] [] (some sub) right [])
      (bounds : numericField left x && numericField left y && numericField right key)
      (projection : seriesExpression arg = true)
      (labels : label.all ident && alias.all ident) :
      Membership tables (membership src x y (pairQuery sub key label arg alias)) left.output

private def membership? (tables : Catalog) (q : Q) : Option {out // Membership tables q out} := do
  match eq : q with
  | ⟨.select ⟨[.all none none],some src,some (.inQuery (.row [x,y])
      ⟨.select ⟨[.expression key label,.expression arg alias],some sub,none,[group],none,false,[]⟩,
        [],false,[],none,none,[],false⟩),[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard ((src matches .table ..) && (sub matches .table ..) &&
      roots? 64 src == some true && roots? 64 sub == some true)
    let .ok l := checkSource 1024 .basicV37 tables [] [] (some src) | none
    let .ok r := checkSource 1024 .basicV37 tables [] [] (some sub) | none
    if good : l.uses = [] ∧ r.uses = [] ∧ (numericField l.scope x && numericField l.scope y &&
        numericField r.scope key) = true ∧ seriesExpression arg = true ∧ (label.all ident && alias.all ident) = true then
      if same : key = group then
        return ⟨l.scope.output,by
          rw [eq,←same]
          exact Membership.pair (good.1 ▸ l.valid) (good.2.1 ▸ r.valid) good.2.2.1
            good.2.2.2.1 good.2.2.2.2⟩
    none
  | _ => none

inductive Valid (tables : Catalog) : Q → List Col → Prop where
  | grouped (p : Grouped tables q out) : Valid tables q out
  | membership (p : Membership tables q out) : Valid tables q out
  | derived (child : Grouped tables q out)
      (right : SourceValid .basicV37 tables [] [] (some src) r [])
      (alias : ident name = true) (distinct : JoinAliasesDistinct (.ofOutput name out) r)
      (test : JoinTest (.ofOutput name out ++ r) k j)
      (width : (joinScope k (.ofOutput name out) r).output.length ≤ 1664) :
      Valid tables (fromQuery [.all none] (.join k (.derived q name [] false) src j))
        (joinScope k (.ofOutput name out) r).output

private def valid? (tables : Catalog) (q : Q) : Option {out // Valid tables q out} := do
  if let some g := grouped? tables q then return ⟨_,.grouped g.property⟩
  if let some m := membership? tables q then return ⟨_,.membership m.property⟩
  match eq : q with
  | ⟨.select ⟨[.all none none],some (.join k (.derived child name [] false) src j),
        none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (((src matches .table ..) || (src matches .derived _ _ _ false)) && (roots? 64 src).isSome)
    let g ← grouped? tables child
    let .ok r := checkSource 1024 .basicV37 tables [] [] (some src) | none
    let l := SelectContract.Scope.ofOutput name g.val
    let test ← joinTest? (l ++ r.scope) k j
    if h : r.uses = [] ∧ ident name = true ∧ JoinAliasesDistinct l r.scope ∧
        (joinScope k l r.scope).output.length ≤ 1664 then
      return ⟨(joinScope k l r.scope).output,by
        rw [eq]
        exact Valid.derived g.property (h.1 ▸ r.valid) h.2.1 h.2.2.1 test.down h.2.2.2⟩
    none
  | _ => none

structure Certificate (q : Q) where
  supplied : String
  tables : Catalog
  onlyTables : PLpgSQL.LocalValue.tablesOnly supplied = true
  decoded : Advanced.decodeCatalogJson supplied = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  columns : List Col
  proof : Valid tables q columns

def Certificate.issue (_ : Certificate q) : Option Diagnostic := none

private def certify (schema : String) (q : Q) : Option {c : Certificate q // c.supplied = schema} := do
  if h : PLpgSQL.LocalValue.tablesOnly schema = true then
    match decoded : Advanced.decodeCatalogJson schema with
    | .ok t =>
      guard (!t.isEmpty)
      let .ok env := checkEnvironment .basicV37 t [] | none
      let p ← valid? t q
      return ⟨⟨schema,t,h,decoded,env.down,p.val,p.property⟩,rfl⟩
    | _ => none
  none

def check? (schema : String) (q : Q) : Option (Certificate q) :=
  (certify schema q).map Subtype.val

theorem accepted {schema q} {c : Certificate q} (checked : check? schema q = some c) :
    c.supplied = schema ∧ Advanced.decodeCatalogJson schema = .ok c.tables ∧
    EnvironmentEvidence .basicV37 c.tables [] ∧ Valid c.tables q c.columns := by
  obtain ⟨w,_,eq⟩ := Option.map_eq_some_iff.mp checked
  subst c
  exact ⟨w.property,(congrArg Advanced.decodeCatalogJson w.property.symm).trans w.val.decoded,w.val.environment,w.val.proof⟩

end SQLean.SuppliedRowAggregates
