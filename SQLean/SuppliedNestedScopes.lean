import SQLean.SchemaJson
import SQLean.SuppliedGroupExpressions
import SQLean.SuppliedCompositeScopes
import SQLean.WindowContract.Checker
import SQLean.CorrelatedContract.Checker

/-! SELECT derivations for nested queries. Keep CTE bindings apart from
lexical row scopes. A SubLink sees the current row and all enclosing rows.
A plain FROM subquery sees only enclosing levels. LATERAL additionally
exposes the preceding input of a supported join. -/
namespace SQLean.SuppliedNestedScopes
open Advanced SelectContract

def profileName := "sqlean-pg16-supplied-nested-scopes-v0.1"

def conditions := [
  "The visible tables and their columns are exactly the supplied ordinary table descriptors. Operators, casts and functions have stock PostgreSQL 16.15 signatures.",
  "The result covers parse analysis and output columns. Cardinality of scalar subqueries, recursive termination, arithmetic errors and permissions are execution conditions."]

private abbrev Q := Advanced.Query
private abbrev E := Advanced.Expr
private abbrev F := Advanced.From
private abbrev S := SelectContract.Scope
private abbrev Cols := List OutputColumn
private abbrev Levels := List S
private abbrev Children := Levels → SubqueryJudgment

/-- Each application of a child checker supplies a strictly smaller query
derivation. Parameter occurrences are excluded throughout this profile. -/
abbrev Run (child : Children) :=
  (levels : Levels) → (env : CTEEnv) → (q : Q) → Option {cols // child levels env q cols []}

private def sub (run : Run child) (levels : Levels) (env : CTEEnv) :
    SubqueryChecker (child levels) env := fun q => do
  let some checked := run levels (CTEEnv.nested env) q
    | throw (unsupported "nested_scope" "This child requires additional scope rules")
  return ⟨checked.val,[],checked.property⟩

/-- Require agreement between the lexical lookup and the row sent to
the scalar checker. The checker recursively types each child itself. -/
private def visible (levels : Levels) : E → Bool
  | .scalarQuery _ | .exists _ | .arrayQuery _ => true
  | .inQuery (.row cells) _ => cells.all (CorrelatedContract.scopedScalar levels)
  | .inQuery e _ | .quantifiedQuery _ _ e _ => visible levels e
  | .binary _ x y | .greatest [x,y] | .least [x,y] => visible levels x && visible levels y
  | .unary _ e | .cast e _ | .isNull e _ => visible levels e
  | e => CorrelatedContract.scopedScalar levels e

private def plainSource : Option F → Bool
  | none | some (.table ..) => true
  | some (.derived ⟨.values _,[],false,[],none,none,[],_⟩ _ _ false) => true
  | _ => false

inductive Leaf (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv)
    (preceding : Option S) : Option F → S → Prop where
  | localInput (plain : plainSource src = true)
      (typed : SourceValid .basicV37 ts [] env src s []) : Leaf ts child outer env preceding src s
  | derived (typed : child ((if lat then preceding.toList else []) ++ outer)
        (CTEEnv.nested env) q output [])
      (aliasOk : WindowContract.exactName name = true) (width : ColumnAliasesValid aliases output) :
      Leaf ts child outer env preceding (some (.derived q name aliases lat))
        (SelectContract.Scope.ofOutput name (renameOutput aliases output))

private def leaf? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv)
    (preceding : Option S) (src : Option F) :
    Option {s // Leaf ts child outer env preceding src s} := do
  if plain : plainSource src then
    if let .ok checked := checkSource 1024 .basicV37 ts [] env src then
      if closed : checked.uses = [] then
        return ⟨_,.localInput plain (closed ▸ checked.valid)⟩
  match shape : src with
  | some (.derived q name aliases lat) =>
    let cols ← run ((if lat then preceding.toList else []) ++ outer) (CTEEnv.nested env) q
    if ok : WindowContract.exactName name = true ∧ ColumnAliasesValid aliases cols.val then
      return ⟨_,shape.symm ▸ Leaf.derived (ts := ts) cols.property ok.1 ok.2⟩
    none
  | _ => none

/-- Join predicates see the two inputs and the enclosing query levels.
A lateral subquery may also see the immediate left input. Restrict
nested operands to independent trees unless their full list of
preceding lateral bindings is represented. -/
private def independent : F → Bool
  | .table .. | .derived _ _ _ false => true
  | .join _ l r _ => independent l && independent r
  | .decorated base (.alias ..) [] => independent base
  | _ => false

inductive Branch (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv) :
    Option S → Option F → S → Prop where
  | leaf (bound : Leaf ts child outer env prev src s) : Branch ts child outer env prev src s
  | product (lhs : Branch ts child outer env none (some l) a)
      (rhs : Branch ts child outer env (some a) (some r) b)
      (distinct : JoinAliasesDistinct a b)
      (cross : test = Advanced.JoinCondition.comma ∨ test = .none) :
      Branch ts child outer env none (some (.join .cross l r test)) (a ++ b)
  | qualified (lhs : Branch ts child outer env none (some l) a)
      (rhs : Branch ts child outer env (some a) (some r) b)
      (nested : prev.isSome → independent (.join k l r (.on e)) = true)
      (distinct : JoinAliasesDistinct a b) (kind : k = JoinKind.inner ∨ k = .left)
      (safe : CorrelatedContract.scopedScalar ((a ++ b) :: outer) e = true)
      (pred : PredicateValidCore NoSubqueries .basicV37 [] env
        (CorrelatedContract.overlay ((a ++ b) :: outer)) (some e) []) :
      Branch ts child outer env prev (some (.join k l r (.on e))) (joinScope k a b)
  | merged (lhs : Branch ts child outer env none (some l) a)
      (rhs : Branch ts child outer env none (some r) b)
      (ordinary : independent l && independent r)
      (distinct : JoinAliasesDistinct a b) (kind : k ≠ JoinKind.cross)
      (names : keys ≠ [] ∧ keys.Nodup)
      (typed : JoinKeysValid k a.output b.output keys cols) :
      Branch ts child outer env none (some (.join k l r (.using keys)))
        (mergedJoinScope k a b keys cols)
  | alias (base : Branch ts child outer env none (some (.join k l r test)) s)
      (localOnly : independent (.join k l r test) = true)
      (names : WindowContract.exactName name = true ∧ ColumnAliasesValid aliases s.output)
      (plain : s.starOutput = none) :
      Branch ts child outer env prev (some (.decorated (.join k l r test) (.alias name aliases) []))
        (SelectContract.Scope.ofOutput name (renameOutput aliases s.output))

private def branch? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv) :
    Nat → (prev : Option S) → (src : Option F) → Option {s // Branch ts child outer env prev src s}
  | 0,_,_ => none
  | fuel+1,prev,src => do
    match shape : src with
    | some (.decorated (.join k l r test) (.alias name aliases) []) =>
      let s ← branch? ts run outer env fuel none (some (.join k l r test))
      if ok : independent (.join k l r test) = true ∧
          (WindowContract.exactName name = true ∧ ColumnAliasesValid aliases s.val.output) ∧
          s.val.starOutput = none then
        return ⟨_,shape.symm ▸ Branch.alias s.property ok.1 ok.2.1 ok.2.2⟩
      none
    | some (.join k l r test) =>
      let a ← branch? ts run outer env fuel none (some l)
      match cond : test with
      | .using keys =>
        let b ← branch? ts run outer env fuel none (some r)
        if ok : prev = none ∧ (independent l && independent r) = true ∧
            JoinAliasesDistinct a.val b.val ∧ k ≠ .cross ∧ keys ≠ [] ∧ keys.Nodup then
          let cols ← (checkJoinKeys k a.val.output b.val.output keys).toOption
          return ⟨mergedJoinScope k a.val b.val keys cols.val,by
            rw [shape,cond,ok.1]
            exact .merged a.property b.property ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 cols.property⟩
        none
      | _ =>
        let b ← branch? ts run outer env fuel (some a.val) (some r)
        if fresh : JoinAliasesDistinct a.val b.val then
          if cross : prev = none ∧ k = .cross ∧ (test = .comma ∨ test = .none) then
            return ⟨a.val ++ b.val,by
              rw [shape,cross.1,cross.2.1]
              exact .product a.property b.property fresh cross.2.2⟩
          if kind : k = .inner ∨ k = .left then
            match clause : test with
            | .on e =>
              let levels := (a.val ++ b.val) :: outer
              if safe : (prev.isSome → independent (.join k l r (.on e)) = true) ∧
                  CorrelatedContract.scopedScalar levels e = true then
                let pred ← (checkPredicateCore NoSubqueries env noSubqueryChecker 1024 .basicV37 []
                  (CorrelatedContract.overlay levels) (some e)).toOption
                if closed : pred.val = [] then
                  return ⟨joinScope k a.val b.val,by
                    rw [shape,clause]
                    exact .qualified a.property b.property safe.1 fresh kind safe.2 (closed ▸ pred.property)⟩
              none
            | _ => none
        none
    | _ =>
      let s ← leaf? ts run outer env prev src
      return ⟨_,.leaf s.property⟩

abbrev Input (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv) :=
  Branch ts child outer env none

private def input? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv) :=
  branch? ts run outer env 128 none

private def localStar (s : S) (levels : Levels) : Advanced.SelectItem → Bool
  | .all q ns => !(s.starColumns q ns).isEmpty
  | .expression e _ => visible levels e

inductive Targets (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv) (s : S) :
    List Advanced.SelectItem → Cols → Prop where
  | nil : Targets ts child outer env s [] []
  | scalar (checked : ItemsValidCore (child (s :: outer)) .basicV37 [] env
        (CorrelatedContract.overlay (s :: outer)) [item] out [])
      (bound : localStar s (s :: outer) item = true) (tail : Targets ts child outer env s rest cols) :
      Targets ts child outer env s (item :: rest) (out ++ cols)
  | ranking (keys : WindowContract.KeysValid .basicV37 ts [] s (WindowContract.keys w))
      (ok : name.all WindowContract.exactName = true) (tail : Targets ts child outer env s rest cols) :
      Targets ts child outer env s (.expression (.rowNumber w) name :: rest)
        (WindowContract.rowNumberColumn name :: cols)

private def targets? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv) (s : S) :
    (items : List Advanced.SelectItem) → Option {cols // Targets ts child outer env s items cols}
  | [] => some ⟨[],.nil⟩
  | item :: rest => do
    let tail ← targets? ts run outer env s rest
    match shape : item with
    | .expression (.rowNumber w) name =>
      if ok : name.all WindowContract.exactName then
        let keys ← (WindowContract.checkKeys .basicV37 ts [] s 1024 (WindowContract.keys w)).toOption
        return ⟨_,shape.symm ▸ Targets.ranking keys.down ok tail.property⟩
      none
    | _ =>
      if bound : localStar s (s :: outer) item then
        let cols ← (checkItemsCore (child (s :: outer)) env (sub run (s :: outer) env) 1024
          .basicV37 [] (CorrelatedContract.overlay (s :: outer)) [item]).toOption
        if closed : cols.uses = [] then
          return ⟨_,.scalar (closed ▸ cols.valid) bound tail.property⟩
      none

/-- Restrict aggregate ownership to a direct operand of the local row.
No free outer variable may shift the aggregate to an enclosing query. -/
private def localAggregate : Advanced.SelectItem → Bool
  | .expression .countAll _ => true
  | .expression (.aggregate _ (.column ..) false) _
  | .expression (.aggregate _ (.cast (.column ..) _) false) _ => true
  | _ => false

inductive Projection (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv) (s : S)
    (items : List Advanced.SelectItem) (cols : Cols) : Prop where
  | ordinary (typed : Targets ts child outer env s items cols)
  | grouped (localInputs : items.all localAggregate = true)
      (typed : AggregateContract.ItemsValid .basicV37 ts [] s [] items cols [])

private def project? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv)
    (s : S) (items : List Advanced.SelectItem) :
    Option {cols // Projection ts child outer env s items cols} := do
  if localInputs : items.all localAggregate then
    let ⟨out,typed⟩ ← (AggregateContract.checkItems .basicV37 ts [] s [] 1024 items).toOption
    if closed : typed.val = [] then
      return ⟨out,.grouped localInputs (closed ▸ typed.property)⟩
    none
  else
    let cols ← targets? ts run outer env s items
    return ⟨_,.ordinary cols.property⟩

/-- Row IN lists compare the left constructor to every alternative.
A null component is typed in the context of its opposite field, not by
choosing an anonymous record type for the entire list. -/
private def rowCell : E → Bool
  | .literal (.int _) | .null => true
  | _ => false

inductive Alternatives (env : CTEEnv) (s : S) (left : List E) : List E → Prop where
  | nil : Alternatives env s left []
  | cons (constants : fields.all rowCell = true)
      (equal : ExprValidCore NoSubqueries [] env s
        (.binary .eq (.row left) (.row fields)) t [])
      (tail : Alternatives env s left rest) :
      Alternatives env s left (.row fields :: rest)

private def alternatives? (env : CTEEnv) (s : S) (left : List E) :
    (rows : List E) → Option (PLift (Alternatives env s left rows))
  | [] => some ⟨.nil⟩
  | .row fields :: rest => do
    if constants : fields.all rowCell then
      let eq ← (checkRowComparisonCore NoSubqueries env noSubqueryChecker 1024 [] s .eq left fields).toOption
      if closed : eq.uses = [] then
        return ⟨.cons constants (closed ▸ eq.valid) (← alternatives? env s left rest).down⟩
    none
  | _ => none

inductive Filter (child : Children) (levels : Levels) (env : CTEEnv) : Option E → Prop where
  | plain (safe : pred.all (visible levels) = true)
      (filter : PredicateValidCore (child levels) .basicV37 [] env
        (CorrelatedContract.overlay levels) pred []) : Filter child levels env pred
  | rows (arg : left.length > 1 ∧ left.all (CorrelatedContract.scopedScalar levels) = true)
      (nonempty : rows ≠ [])
      (checked : Alternatives env (CorrelatedContract.overlay levels) left rows) :
      Filter child levels env (some (.inList (.row left) rows))

private def filter? (run : Run child) (levels : Levels) (env : CTEEnv) (pred : Option E) :
    Option (PLift (Filter child levels env pred)) := do
  if safe : pred.all (visible levels) then
    let filter ← (checkPredicateCore (child levels) env (sub run levels env) 1024 .basicV37 []
      (CorrelatedContract.overlay levels) pred).toOption
    if closed : filter.val = [] then
      return ⟨.plain safe (closed ▸ filter.property)⟩
    none
  match h : pred with
  | some (.inList (.row left) rows) =>
    if ok : (left.length > 1 ∧ left.all (CorrelatedContract.scopedScalar levels) = true) ∧
        rows ≠ [] then
      let checked ← alternatives? env (CorrelatedContract.overlay levels) left rows
      return ⟨h.symm ▸ Filter.rows ok.1 ok.2 checked.down⟩
    none
  | _ => none

private def references (items : List Advanced.SelectItem) : Bool :=
  !items.isEmpty && items.all (fun item => item matches .expression (.column ..) _)

private def columnsOnly (q : Q) : Bool :=
  match q.body with
  | .select s => references s.items
  | _ => false

inductive Body (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv) :
    Advanced.QueryBody → Cols → Prop where
  | select (source : Input ts child outer env src s)
      (targets : Projection ts child outer env s items out)
      (filter : Filter child (s :: outer) env pred)
      (distinctOK : distinct = false ∨ references items = true)
      (comparable : DistinctAllowed distinct out)
      (collations : DistinctCollations distinct (knownColumns out)) :
      Body ts child outer env (.select ⟨items,src,pred,[],none,distinct,[]⟩) out
  | keys (source : Input ts child outer env src s)
      (localKeys : references items = true)
      (frame : SuppliedGroupExpressions.frame? s items groups = some f)
      (project : GroupingContract.BoundProjection f items out) :
      Body ts child outer env (.select ⟨items,src,none,groups,none,false,[]⟩) out
  | combine (known : columnsOnly l && columnsOnly r)
      (lhs : child outer (CTEEnv.nested env) l a [])
      (rhs : child outer (CTEEnv.nested env) r b [])
      (align : SetColumnsValid op all (knownColumns a) (knownColumns b) out) :
      Body ts child outer env (.set op all l r) out
  | singleton (safe : visible (.empty :: outer) e = true)
      (cell : ItemsValidCore (child (.empty :: outer)) .basicV37 [] env
        (CorrelatedContract.overlay (.empty :: outer)) [.expression e (some "column1")] [col] []) :
      Body ts child outer env (.values [[e]]) [col]

private def body? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv)
    (body : Advanced.QueryBody) : Option {cols // Body ts child outer env body cols} := do
  match shape : body with
  | .select ⟨items,src,pred,[],none,distinct,[]⟩ =>
    let source ← input? ts run outer env src
    let cols ← project? ts run outer env source.val items
    let filter ← filter? run (source.val :: outer) env pred
    if ok : (distinct = false ∨ references items = true) ∧ DistinctAllowed distinct cols.val ∧
        DistinctCollations distinct (knownColumns cols.val) then
      return ⟨_,shape.symm ▸ Body.select source.property cols.property filter.down ok.1 ok.2.1 ok.2.2⟩
    none
  | .select ⟨items,src,none,groups,none,false,[]⟩ =>
    let source ← input? ts run outer env src
    if direct : references items then
      let some ⟨f,hf⟩ := (SuppliedGroupExpressions.frame? source.val items groups).attach | none
      let cols ← GroupingContract.checkBoundProjection f items
      return ⟨_,shape.symm ▸ Body.keys source.property direct hf cols.property⟩
    none
  | .set op all l r =>
    if direct : (columnsOnly l && columnsOnly r) then
      let a ← run outer (CTEEnv.nested env) l
      let b ← run outer (CTEEnv.nested env) r
      let cols ← (checkSetColumns 1024 op all (knownColumns a.val) (knownColumns b.val)).toOption
      return ⟨_,shape.symm ▸ Body.combine direct a.property b.property cols.property⟩
    none
  | .values [[e]] =>
    let levels := SelectContract.Scope.empty :: outer
    if safe : visible levels e then
      let cell ← (checkItemsCore (child levels) env (sub run levels env) 1024 .basicV37 []
        (CorrelatedContract.overlay levels) [.expression e (some "column1")]).toOption
      match width : cell.output, uses : cell.uses with
      | [col], [] =>
        return ⟨_,shape.symm ▸ Body.singleton (ts := ts) safe (by have h := cell.valid; rw [width,uses] at h; exact h)⟩
      | _, _ => none
    else none
  | _ => none

/-- Self-reference has one permitted occurrence. The recursive term
reads one table directly, with no aggregate or outer-join ownership
questions. Both arms must expose one column. -/
private def recursiveParts (c : Advanced.CTE) : Option (Q × Q) := do
  let ⟨.set .union _ anchor step,[],false,[],none,none,[],_⟩ := c.query | none
  let ⟨.select ⟨[.expression expr _],some (.table name _ _ none),pred,[],none,false,[]⟩,
    [],false,[],none,none,[],_⟩ := step | none
  guard (name == c.name && (recursiveReferences c.name false false anchor).count == 0 &&
    recursiveReferences c.name false true step == ⟨1,true⟩ &&
    CorrelatedContract.scopedScalar [] expr && pred.all (CorrelatedContract.scopedScalar []))
  return (anchor,step)

private def recursiveBinding (c : Advanced.CTE) (col : OutputColumn) : CTEBinding :=
  ⟨c.name,recursiveOutput (renameOutput c.columns [col]),.ordinary⟩

private def sameInteger (x y : OutputColumn) : Bool :=
  [.smallInt,.int32,.int64].contains x.type.base && x.type.base == y.type.base

structure Arms (child : Children) (outer : Levels) (env : CTEEnv) (c : Advanced.CTE)
    (x y : OutputColumn) : Prop where
  terms : ∃ anchor step, recursiveParts c = some (anchor,step) ∧
    child outer (CTEEnv.nested env) anchor [x] [] ∧ ColumnAliasesValid c.columns [x] ∧
    child outer (recursiveBinding c x :: CTEEnv.nested env) step [y] []

private def arms? (run : Run child) (outer : Levels) (env : CTEEnv) (c : Advanced.CTE) :
    Option {pair : OutputColumn × OutputColumn // Arms child outer env c pair.1 pair.2} := do
  match shape : recursiveParts c with
  | none => none
  | some (anchor,step) =>
    let base ← run outer (CTEEnv.nested env) anchor
    match width : base.val with
    | [x] =>
      if names : ColumnAliasesValid c.columns [x] then
        let term ← run outer (recursiveBinding c x :: CTEEnv.nested env) step
        match one : term.val with
        | [y] =>
          return ⟨(x,y),⟨anchor,step,shape,width ▸ base.property,names,one ▸ term.property⟩⟩
        | _ => none
      else none
    | _ => none

inductive Definition (child : Children) (outer : Levels) (env : CTEEnv) (c : Advanced.CTE) :
    Bool → CTEBinding → Prop where
  | plain (typed : child outer (CTEEnv.nested env) c.query cols [])
      (names : ColumnAliasesValid c.columns cols) :
      Definition child outer env c false ⟨c.name,renameOutput c.columns cols,.ordinary⟩
  | recursive (typed : Arms child outer env c x y)
      (compatible : sameInteger x y = true) :
      Definition child outer env c true (recursiveBinding c x)

private def definition? (run : Run child) (outer : Levels) (env : CTEEnv) (c : Advanced.CTE)
    (recursive : Bool) : Option {b // Definition child outer env c recursive b} := do
  match mode : recursive with
  | false =>
    let typed ← run outer (CTEEnv.nested env) c.query
    if names : ColumnAliasesValid c.columns typed.val then
      return ⟨_,mode.symm ▸ Definition.plain typed.property names⟩
    none
  | true =>
    let pair ← arms? run outer env c
    if same : sameInteger pair.val.1 pair.val.2 then
      return ⟨_,mode.symm ▸ Definition.recursive pair.property same⟩
    none

inductive Step (ts : Catalog) (child : Children) (outer : Levels) (env : CTEEnv)
    (q : Q) (cols : Cols) : Prop where
  | plain (simple : q.ctes = [] ∧ q.recursive = false ∧ q.orderBy = [] ∧ q.locking = [])
      (typed : Body ts child outer env q.body cols)
      (lim : PaginationValidCore NoSubqueries .basicV37 [] env q.limit [])
      (off : PaginationValidCore NoSubqueries .basicV37 [] env q.offset [])
      (width : cols ≠ [] ∧ cols.length ≤ 1664)
  | binding (names : CTENamesValid q.ctes) (head : q.ctes = c :: rest)
      (supported : c.options.traversal = false ∧ (q.recursive = false ∨ rest = []))
      (typed : Definition child outer env c q.recursive b)
      (tail : child outer (b :: env) {q with ctes := rest,recursive := false} cols [])

private def step? (ts : Catalog) (run : Run child) (outer : Levels) (env : CTEEnv) (q : Q) :
    Option {cols // Step ts child outer env q cols} := do
  match head : q.ctes with
  | [] =>
    if simple : q.recursive = false ∧ q.orderBy = [] ∧ q.locking = [] then
      let cols ← body? ts run outer env q.body
      let page := checkPaginationCore NoSubqueries env noSubqueryChecker 1024 .basicV37 []
      let lim ← (page q.limit).toOption
      let off ← (page q.offset).toOption
      if closed : lim.val = [] ∧ off.val = [] ∧ cols.val ≠ [] ∧ cols.val.length ≤ 1664 then
        return ⟨_,.plain ⟨head,simple⟩ cols.property (closed.1 ▸ lim.property)
          (closed.2.1 ▸ off.property) closed.2.2⟩
    none
  | c :: rest =>
    if ok : CTENamesValid q.ctes ∧ c.options.traversal = false ∧ (q.recursive = false ∨ rest = []) then
      let binding ← definition? run outer env c q.recursive
      let tail ← run outer (binding.val :: env) {q with ctes := rest,recursive := false}
      return ⟨_,.binding ok.1 head ok.2 binding.property tail.property⟩
    none

def Derivation (ts : Catalog) : Nat → Children
  | 0 => fun _ _ _ _ _ => False
  | n + 1 => fun levels env q cols uses => uses = [] ∧ Step ts (Derivation ts n) levels env q cols

def run? (ts : Catalog) : (n : Nat) → Run (Derivation ts n)
  | 0 => fun _ _ _ => none
  | n + 1 => fun levels env q => do
    let proof ← step? ts (run? ts n) levels env q
    return ⟨proof.val,rfl,proof.property⟩

/-- The recursive CTE's anchor determines its exposed type. For two
integer columns UNION selects the wider type, which must agree with
that original anchor. Both arms are checked before this comparison. -/
def widens (x y : OutputColumn) : Bool :=
  match x.type.base, y.type.base with
  | .smallInt, .int32 | .smallInt, .int64 | .int32, .int64 => true
  | _, _ => false

private def recursiveRight (q : Q) : Option (F × Advanced.CTE) := do
  let .select s := q.body | none
  let some (.join .cross left (.derived right _ _ true) _) := s.source | none
  let [c] := right.ctes | none
  guard (q.ctes.isEmpty && !q.recursive && right.recursive && !c.name.isEmpty && !c.options.traversal)
  return (left,c)

structure Conflict (ts : Catalog) (q : Q) : Prop where
  evidence : ∃ l c s x y, recursiveRight q = some (l,c) ∧
    Leaf ts (Derivation ts 11) [] [] none (some l) s ∧
    Arms (Derivation ts 10) [s] [] c x y ∧ widens x y = true

private def conflict? (ts : Catalog) (q : Q) : Option (PLift (Conflict ts q)) := do
  match shape : recursiveRight q with
  | none => none
  | some (l,c) =>
    let left ← leaf? ts (run? ts 11) [] [] none (some l)
    let pair ← arms? (run? ts 10) [left.val] [] c
    if different : widens pair.val.1 pair.val.2 then
      return ⟨⟨l,c,left.val,_,_,shape,left.property,pair.property,different⟩⟩
    none

def mismatch : Diagnostic :=
  ⟨"postgresql.42804","The recursive union widens its non-recursive integer column"⟩

inductive Decision (ts : Catalog) (q : Q) : Cols → Option Diagnostic → Prop where
  | accepted (typed : Derivation ts 12 [] [] q cols []) : Decision ts q cols none
  | rejected (proof : Conflict ts q) : Decision ts q [] (some mismatch)

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : Advanced.decodeCatalogJson schema = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  columns : Cols
  issue : Option Diagnostic
  valid : Decision tables q columns issue

/-- The generic renderer guard defers range decorations. Check an
outer join alias and its labels separately, then inspect the rest of
the syntax. The binding proof below still receives the original tree. -/
private def inspectable (schema : String) (q : Q) : Bool := Id.run do
  if (RenderContract.inspectQuery q).isOk then return true
  -- Preserve the composite certificate and its catalog conditions for
  -- aliased joins that already have a physical row descriptor.
  if (SuppliedCompositeScopes.check? schema q).isSome then return false
  let .select s := q.body | return false
  let some src := s.source | return false
  let (base,append) : F × (F → F) := match src with
    | .join .cross l r c => (l,fun x => Advanced.From.join .cross x r c)
    | _ => (src,id)
  let .decorated (.join k l r c) (.alias n names) [] := base | return false
  unless WindowContract.exactName n && names.all WindowContract.exactName do return false
  let core := {s with source := some (append (.join k l r c))}
  return (RenderContract.inspectQuery {q with body := .select core}).isOk

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (fields.size == 1)
  guard (inspectable schema q)
  match supplied : Advanced.decodeCatalogJson schema with
  | .error _ => none
  | .ok ts =>
    guard (!ts.isEmpty)
    let env ← (checkEnvironment .basicV37 ts []).toOption
    if let some checked := run? ts 12 [] [] q then
      return ⟨ts,supplied,env.down,checked.val,none,.accepted checked.property⟩
    let conflict ← conflict? ts q
    return ⟨ts,supplied,env.down,[],some mismatch,.rejected conflict.down⟩

theorem Certificate.input (cert : Certificate schema q) (success : cert.issue = none) :
    Advanced.decodeCatalogJson schema = .ok cert.tables ∧
    Step cert.tables (Derivation cert.tables 11) [] [] q cert.columns := by
  have proof := cert.valid
  generalize cert.columns = cols at proof ⊢
  rw [success] at proof
  cases proof with
  | accepted typed =>
    change _ ∧ Step _ (Derivation _ 11) _ _ _ _ at typed
    exact ⟨cert.supplied,typed.2⟩

theorem Certificate.rejection (cert : Certificate schema q) (error : cert.issue = some d) :
    d = mismatch ∧ cert.columns = [] ∧ Conflict cert.tables q := by
  have proof := cert.valid
  generalize cert.columns = cols at proof ⊢
  rw [error] at proof
  cases proof with
  | rejected cause => exact ⟨rfl,rfl,cause⟩

end SQLean.SuppliedNestedScopes
