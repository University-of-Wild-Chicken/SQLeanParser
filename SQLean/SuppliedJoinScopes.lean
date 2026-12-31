import SQLean.LateralContract.Checker
import SQLean.SchemaJson
import SQLean.PLpgSQL.LocalValue

/-! LATERAL parses the right operand of a join before the two operands
are merged. A nested item can therefore see two same-level aliases.
An aggregate whose only argument belongs to that enclosing FROM level
is forbidden there, even when its SELECT has a local FROM clause. -/
namespace SQLean.SuppliedJoinScopes
open Advanced SelectContract
abbrev S := SelectContract.Scope
abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev F := Advanced.From

def profileName := "sqlean-pg16-supplied-join-scopes-v0.1"
def conditions := [
  "The supplied tables are the visible ordinary relations. Column and range names are resolved at their original SELECT levels.",
  "The selected operators, functions, aggregates and information_schema domains have their stock PostgreSQL 16.15 definitions with no competing overloads. This checks analysis, independently of planning and execution."]

def ambiguous : Diagnostic :=
  ⟨"postgresql.42P09", "Two visible relations bind the lateral qualifier at the same query level"⟩
def misplaced : Diagnostic :=
  ⟨"postgresql.42803", "An aggregate owned by the outer query cannot occur in its own FROM clause"⟩

private def table : F → Bool
  | .table .. => true
  | _ => false

private def integral (s : S) (a n : Name) : Bool :=
  match (s.columns (some a)).filter (·.name == n) with
  | [col] => (col.type.base matches .smallInt | .int32 | .int64)
  | _ => false

private def maxOrMin (fn : AggregateFn) := fn == .max || fn == .min

private def comma (k : JoinCondition) : Bool := k == .comma || k == .none

private def plain (items : List Advanced.SelectItem) (src : Option F) (w : Option E := none) : Q :=
  {body := .select {items,source := src,whereClause := w}}

inductive Obstruction (ts : Catalog) : F → Diagnostic → Prop where
  | repeated (left : SourceValid .basicV37 ts [] [] (some lhs) l [])
      (right : SourceValid .basicV37 ts [] [] (some rhs) r [])
      (simple : table lhs && table rhs)
      (outer : (l.matchingRelations a).length = 1)
      (inner : (r.matchingRelations a).length = 1)
      (cross : comma x && comma y) :
      Obstruction ts (.join .cross lhs (.join .cross rhs (.derived
        (plain [.expression (.column (some a) n) label] none) alias names true) y) x) ambiguous
  | outerAggregate (left : SourceValid .basicV37 ts [] [] (some lhs) l [])
      (right : SourceValid .basicV37 ts [] [] (some rhs) r [])
      (simple : table lhs && table rhs)
      (outer : integral l a n = true)
      (inner : r.matchingRelations a = [])
      (fn : maxOrMin f = true) (cross : comma x = true) :
      Obstruction ts (.join .cross lhs (.derived (plain
        [.expression (.aggregate f (.column (some a) n) distinct) label] (some rhs)) alias names true) x) misplaced

private def bind? (ts : Catalog) (src : F) :
    Option {s // SourceValid .basicV37 ts [] [] (some src) s []} := do
  let c ← (checkSource 1024 .basicV37 ts [] [] (some src)).toOption
  if h : c.uses = [] then return ⟨_, h ▸ c.valid⟩
  none

private def obstruction? (ts : Catalog) : (src : F) → Option {d // Obstruction ts src d}
  | .join .cross l (.join .cross r (.derived
      ⟨.select ⟨[.expression (.column (some a) _ none) _],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ _ _ true) y) x => do
    let p ← bind? ts l
    let q ← bind? ts r
    if h : (table l && table r) = true ∧ (p.val.matchingRelations a).length = 1 ∧
        (q.val.matchingRelations a).length = 1 ∧ (comma x && comma y) = true then
      return ⟨_,.repeated p.property q.property h.1 h.2.1 h.2.2.1 h.2.2.2⟩
    none
  | .join .cross l (.derived ⟨.select ⟨[.expression (.aggregate f (.column (some a) n none) _) _],
        some r,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ _ _ true) x => do
    let p ← bind? ts l
    let q ← bind? ts r
    if h : (table l && table r) = true ∧ integral p.val a n = true ∧ q.val.matchingRelations a = [] ∧
        maxOrMin f = true ∧ comma x = true then
      return ⟨_,.outerAggregate p.property q.property h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    none
  | _ => none

/-- A stock cardinal_number is a domain over int4. Keep a separate
qualified identity for its SQL type through outer-join null extension. -/
private def cardinal (v : Nat) (label : Name) : Advanced.SelectItem :=
  .expression (.cast (.literal (.int v)) ⟨.named (some "information_schema") "cardinal_number",[]⟩) (some label)

private def randomInput (s : S) : E → Bool
  | .binary .add (.call path [.column (some a) n none]) (.call other []) =>
    builtinName path == some "abs" && builtinName other == some "random" && integral s a n
  | _ => false

private def comparison (s : S) : E → Bool
  | .binary _ (.column (some a) x none) (.column (some b) y none) =>
    integral s a x && integral s b y
  | .binary _ (.column (some a) x none) (.literal (.int n)) => integral s a x && n ≤ 2147483647
  | .literal (.bool _) => true
  | _ => false

structure Filter (s : S) (w : Option E) : Prop where
  comparisonOnly : w.all (comparison s) = true
  checked : PredicateValid .basicV37 [] s w []

private def where? (scope : S) (w : Option E) : Option (PLift (Filter scope w)) := do
  let c ← (checkPredicateCore NoSubqueries [] noSubqueryChecker 1024 .basicV37 [] scope w).toOption
  if h : w.all (comparison scope) = true ∧ c.val = [] then
    return ⟨⟨h.1,h.2 ▸ c.property⟩⟩
  none

private def extension (a label : Name) (s : S) : S :=
  s ++ SelectContract.Scope.ofOutput a [⟨label,⟨.doublePrecision,true⟩,none⟩]

private def domainScope (a label : Name) : S :=
  SelectContract.Scope.ofOutput a [⟨label,⟨.int32,false⟩,none⟩]

inductive Sources (ts : Catalog) : F → S → List (Name × Name) → Prop where
  | physical (base : SourceValid .basicV37 ts [] [] (some t) s []) (ordinary : table t = true) :
      Sources ts t s []
  | derived (base : SourceValid .basicV37 ts [] [] (some t) s []) (ordinary : table t = true)
      (checked : randomInput s e = true) (value : v ≤ 2147483647)
      (ids : [a,label,b,field].all LateralContract.normalized = true)
      (separate : s.matchingRelations b = []) (cross : comma x = true)
      (pred : Filter (extension b field s) w) :
      Sources ts (.derived (plain [cardinal v label] (some (.join .cross t
        (.derived (plain [.expression e none] none) b [field] true) x)) w) a [] false)
        (domainScope a label) [(a,label)]
  | joined (left : Sources ts l a labels) (right : Sources ts r b fields)
      (distinct : JoinAliasesDistinct a b) (ordinary : k ≠ .cross)
      (ok : Filter (a ++ b) (some e)) :
      Sources ts (.join k l r (.on e)) (joinScope k a b) (labels ++ fields)

private def sources? (ts : Catalog) :
    Nat → (src : F) → Option {r : S × List (Name × Name) // Sources ts src r.1 r.2}
  | 0,_ => none
  | m+1,.join k l r (.on e) => do
    let p ← sources? ts m l
    let q ← sources? ts m r
    let pred ← where? (p.val.1 ++ q.val.1) (some e)
    if ok : JoinAliasesDistinct p.val.1 q.val.1 ∧ k ≠ .cross then
      return ⟨(_,_),.joined p.property q.property ok.1 ok.2 pred.down⟩
    none
  | _+1,.derived ⟨.select ⟨[.expression (.cast (.literal (.int v))
          ⟨.named (some "information_schema") "cardinal_number",[]⟩) (some label)],
      some (.join .cross t (.derived ⟨.select ⟨[.expression e none],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ b [field] true) x),w,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ a [] false => do
    let c ← bind? ts t
    let pred ← where? (extension b field c.val) w
    if h : table t = true ∧ randomInput c.val e = true ∧ v ≤ 2147483647 ∧
        [a,label,b,field].all LateralContract.normalized = true ∧ c.val.matchingRelations b = [] ∧
        comma x = true then
      return ⟨(_,_),.derived c.property h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 pred.down⟩
    none
  | _+1,t => do
    if ordinary : table t then
      let base ← bind? ts t
      return ⟨(_,_),.physical base.property ordinary⟩
    none

inductive Decision (ts : Catalog) : Q → List OutputColumn → Option Diagnostic → Prop where
  | error (bad : Obstruction ts src d) :
      Decision ts (plain items (some src) w) [] (some d)
  | projected (source : Sources ts src s domains)
      (domain : (a,n) ∈ domains)
      (field : (s.columns (some a)).filter (·.name == n) = [col])
      (name : label.all LateralContract.normalized = true)
      (filtered : Filter s w) :
      Decision ts (plain [.expression (.column (some a) n) label] (some src) w)
        [{col with name := label.getD n}] none

private def decide? (ts : Catalog) (q : Q) :
    Option {r : List OutputColumn × Option Diagnostic // Decision ts q r.1 r.2} := do
  match shape : q with
  | ⟨.select ⟨items,some src,w,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    if let some bad := obstruction? ts src then
      return ⟨([],some bad.val),shape.symm ▸ Decision.error bad.property⟩
    match target : items with
    | [.expression (.column (some a) n none) label] =>
      let input ← sources? ts 128 src
      let pred ← where? input.val.1 w
      if h : (a,n) ∈ input.val.2 ∧ label.all LateralContract.normalized = true then
        match col : (input.val.1.columns (some a)).filter (·.name == n) with
        | [c] => return ⟨([{c with name := label.getD n}],none),by
            rw [shape,target]
            exact Decision.projected input.property h.1 col h.2 pred.down⟩
        | _ => none
      none
    | _ => none
  | _ => none

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : PLpgSQL.LocalValue.tablesOnly schema = true
  decoded : Advanced.decodeCatalogJson schema = .ok tables
  environment : EnvironmentEvidence .basicV37 tables []
  columns : List OutputColumn
  issue : Option Diagnostic
  proof : Decision tables q columns issue

theorem Certificate.refused (c : Certificate schema q) (bad : c.issue = some d) :
    (d = ambiguous ∨ d = misplaced) ∧ c.columns = [] := by
  have h := c.proof
  generalize c.columns = cols at h ⊢
  rw [bad] at h
  cases h with
  | error e =>
    cases e
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr rfl,rfl⟩

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  if h : PLpgSQL.LocalValue.tablesOnly schema then
    match bound : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      guard (!ts.isEmpty)
      let env ← (checkEnvironment .basicV37 ts []).toOption
      let c ← decide? ts q
      return ⟨ts,h,bound,env.down,c.val.1,c.val.2,c.property⟩
    | _ => none
  none

end SQLean.SuppliedJoinScopes
