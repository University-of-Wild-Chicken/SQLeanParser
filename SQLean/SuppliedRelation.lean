import SQLean.PLpgSQL.LocalValue
import SQLean.SchemaJson
import SQLean.AggregateContract.Checker
import SQLean.VisibleScalar.RowStock

/-! Additional SELECT derivations for supplied ordinary tables. The rules
distinguish a range variable from a shadowing column, preserve the visible
fields after aliasing, and bind lateral inputs before the
inner projection. The catalog is shared by all source derivations. -/
namespace SQLean.SuppliedRelation
open Advanced SelectContract
abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev S := SelectContract.Scope

def profileName := "sqlean-pg16-supplied-relation-v0.1"
def conditions := [
  "The supplied descriptors are the visible ordinary PostgreSQL tables, including their named row types. Table and column aliases are those of the submitted query.",
  "The selected built-in functions, sampling handlers, casts and operators have stock PostgreSQL 16.15 behavior with no competing overloads. This checks analysis and description only."]

private def identifier (n : Name) := !n.isEmpty && n.utf8ByteSize < 64

/-- The alias names the composite only if it has no unqualified column
binding. The effective fields include any column alias list. -/
def whole (scope : S) (name : Name) : Bool :=
  identifier name && !(scope.output.any (·.name == name)) &&
  !["ctid","xmin","xmax","cmin","cmax","tableoid"].contains name &&
  match scope.matchingRelations name with
  | [r] => r.origin.base?.isSome && !r.nullable && r.columns == scope.output
  | _ => false

private def digits : ScalarType → Option Nat
  | .smallInt => some 16
  | .int32 => some 32
  | .int64 => some 64
  | _ => none

private def integral (t : ScalarType) (e : E) : Bool :=
  match digits t, rawIntegerValue e with
  | some bits, some n => (LiteralInput.integerValue (toString n) bits).isOk
  | _, _ => false

/-- The restricted input grammar excludes quoting, escapes and nested
values. A comma separates each integral field, in descriptor order. -/
def recordInput (cols : List OutputColumn) (s : String) : Bool := Id.run do
  unless s.startsWith "(" && s.endsWith ")" do return false
  let parts := ((s.drop 1).dropEnd 1).toString.splitOn ","
  return !cols.isEmpty && cols.length == parts.length && (cols.zip parts).all fun (col,part) =>
    !part.isEmpty && (digits col.type.base).any fun bits =>
      (LiteralInput.integerValue part bits).isOk

private def rowValues (cols : List OutputColumn) (args : List E) : Bool :=
  !cols.isEmpty && args.length == cols.length &&
    (cols.zip args).all (fun (col,v) => integral col.type.base v)

/-- Resolve record equality for an IN list of integral rows. A named
cast or an unknown string uses the underlying relation, never the alias. -/
def comparable (name : Name) (cols : List OutputColumn) : E → Bool
  | .row args => rowValues cols args
  | .cast (.row args) ⟨.named none t,[]⟩ => name == t && rowValues cols args
  | .literal (.text raw) => recordInput cols raw
  | _ => false

/-- An unknown literal cannot be converted to anonymous RECORD input.
Only certify it in a homogeneous list containing a named row cast. -/
def rowContext (values : List E) : Bool :=
  !values.any (fun e => e matches .literal (.text _)) ||
    (values.any (fun e => e matches .cast ..) && !values.any (fun e => e matches .row _))

def jsonType (path : List Name) : Option ScalarType := do
  let n ← builtinName path
  let fact ← VisibleScalar.RowStock.lookup n
  guard (fact.kind == .scalar && !fact.variadic)
  match fact.output with
  | 114 => return .json
  | 3802 => return .jsonb
  | _ => none

/-- A local table contributes no columns to its own sampling arguments.
A lateral percentage may refer to a preceding source. -/
def sampleArg (scope : S) (arg : E) : Bool :=
  match arg with
  | .column a n none =>
    match (scope.columns a).filter (·.name == n) with
    | [col] => implicitCast col.type.base .real
    | _ => false
  | _ => false

private def sampling (method : List Name) (repeatable : Bool) (scope : S) (args : List E) :=
  (builtinName method).any (fun n => n == "bernoulli" || n == "system") &&
    args.length == (if repeatable then 2 else 1) && args.all (sampleArg scope)

private def sampled (src : Advanced.From) (a : Option Name) : Q :=
  {body := .select {items := [.expression .countAll a], source := some src}}

def forbidden (kind : JoinKind) (scope : S) (args : List E) : Bool :=
  (kind == .right || kind == .full) && (args.takeWhile fun a => (rawIntegerValue a).isSome).length < args.length &&
  match (args.dropWhile fun a => (rawIntegerValue a).isSome).head? with
  | some (.column (some r) n none) =>
    (scope.matchingRelations r).length == 1 && ((scope.columns (some r)).filter (·.name == n)).length == 1
  | _ => false

def restricted : Diagnostic :=
  ⟨"postgresql.42P10", "A lateral reference to the left input requires INNER or LEFT JOIN"⟩

inductive Decision (tables : Catalog) : Q → List OutputColumn → Option Diagnostic → Prop where
  | json (source : SourceValid .basicV37 tables [] [] (some (.table n a names ns)) s [])
      (row : whole s ref = true) (stock : jsonType path = some ty)
      (label : alias.all identifier = true) (fn : builtinName path = some name) :
      Decision tables
        {body := .select {items := [.expression (.call path [.column none ref]) alias],
                           source := some (.table n a names ns)}}
        [⟨alias.getD name,⟨ty,true⟩,none⟩] none
  | membership (source : SourceValid .basicV37 tables [] [] (some (.table n a names none)) s [])
      (row : whole s ref = true) (nonempty : values ≠ [])
      (context : rowContext values = true) (compared : values.all (comparable n s.output) = true) :
      Decision tables
        {body := .select {items := [.all none none], source := some (.table n a names none),
                           whereClause := some (.inList (.column none ref) values)}} s.output none
  | sampledCount (source : SourceValid .basicV37 tables [] [] (some left) s [])
      (methodOk : sampling method repeatable s args = true)
      (child : AggregateContract.Valid .basicV37 tables [] (sampled (.table n a names ns) label) out)
      (aliases : ColumnAliasesValid labels out) (ok : identifier alias = true)
      (distinct : JoinAliasesDistinct s (SelectContract.Scope.ofOutput alias (renameOutput labels out)))
      (kind : condn = Advanced.JoinCondition.comma ∨ condn = .none) :
      Decision tables
        {body := .select {items := [.all none none],source := some (.join .cross left
          (.derived (sampled (.decorated (.table n a names ns) (.sample method repeatable) args) label)
            alias labels true) condn)}}
        (s.starColumns none ++ renameOutput labels out) none
  | lateral {sel : Advanced.Select} (source : SourceValid .basicV37 tables [] [] (some left) s [])
      (bad : forbidden kind s args = true) :
      Decision tables {body := .select {sel with source := some (.join kind left
        (.rangeFunction (.call path args) a names lat ord) qual)}} [] (some restricted)

structure Certificate (schema : String) (q : Q) where
  tables : Catalog
  supplied : PLpgSQL.LocalValue.tablesOnly schema = true
  bound : Advanced.decodeCatalogJson schema = .ok tables
  env : EnvironmentEvidence .basicV37 tables []
  columns : List OutputColumn
  issue : Option Diagnostic
  valid : Decision tables q columns issue

theorem Certificate.rejection (c : Certificate schema q) (reported : c.issue = some d) :
    d = restricted ∧ c.columns = [] := by
  have proof := c.valid
  generalize c.columns = cols at proof ⊢
  rw [reported] at proof
  cases proof
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1300000 in
private def derive? (ts : Catalog) (q : Q) :
    Option {r : List OutputColumn × Option Diagnostic // Decision ts q r.1 r.2} := do
  match shape : q with
  | ⟨.select ⟨[.expression (.call path [.column none ref none]) alias],some (.table n a names ns),
      none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let src ← (checkSource 1024 .basicV37 ts [] [] (some (.table n a names ns))).toOption
    if h : src.uses = [] ∧ whole src.scope ref = true ∧ alias.all identifier = true then
      match fn : builtinName path, stock : jsonType path with
      | some _,some _ =>
        return ⟨(_,none),shape.symm ▸ Decision.json (h.1 ▸ src.valid) h.2.1 stock h.2.2 fn⟩
      | _,_ => none
    none
  | ⟨.select ⟨[.all none none],some (.table n a names none),
      some (.inList (.column none ref none) vals),[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let src ← (checkSource 1024 .basicV37 ts [] [] (some (.table n a names none))).toOption
    if h : src.uses = [] ∧ whole src.scope ref = true ∧ vals ≠ [] ∧ rowContext vals = true ∧
        vals.all (comparable n src.scope.output) = true then
      return ⟨(_,none),shape.symm ▸ Decision.membership (h.1 ▸ src.valid) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    none
  | ⟨.select ⟨[.all none none],some (.join .cross left
      (.derived ⟨.select ⟨[.expression .countAll label],some (.decorated (.table n a names ns)
        (.sample method repeatable) args),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ alias labels true)
        condn),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let src ← (checkSource 1024 .basicV37 ts [] [] (some left)).toOption
    let child ← (AggregateContract.check .basicV37 ts [] (sampled (.table n a names ns) label)).toOption
    if h : src.uses = [] ∧ sampling method repeatable src.scope args = true ∧
        ColumnAliasesValid labels child.output ∧ identifier alias = true ∧
        JoinAliasesDistinct src.scope (SelectContract.Scope.ofOutput alias (renameOutput labels child.output)) ∧
        (condn = .comma ∨ condn = .none) then
      return ⟨(_,none),shape.symm ▸ Decision.sampledCount (h.1 ▸ src.valid) h.2.1 child.valid
        h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
    none
  | ⟨.select ⟨items,some (.join kind left (.rangeFunction (.call _ args) _ _ _ _) _),
      w,gs,hav,distinct,onKeys⟩,[],false,[],none,none,[],false⟩ =>
    let src ← (checkSource 1024 .basicV37 ts [] [] (some left)).toOption
    if h : src.uses = [] ∧ forbidden kind src.scope args = true then
      return ⟨([],some restricted),shape.symm ▸ Decision.lateral
        (sel := ⟨items,none,w,gs,hav,distinct,onKeys⟩) (h.1 ▸ src.valid) h.2⟩
    none
  | _ => none

/-- The general renderer excludes TABLESAMPLE. Inspect the surrounding
query without that decoration, and check its method, argument positions
and preceding namespace separately in sampledCount. -/
private def surrounding (q : Q) : Q := Id.run do
  let .select outer := q.body | return q
  let some (.join .cross l (.derived child alias labels true) k) := outer.source | return q
  let .select inner := child.body | return q
  let some (.decorated base (.sample ..) _) := inner.source | return q
  let stripped := {child with body := .select {inner with source := some base}}
  return {q with body := .select {outer with
    source := some (.join .cross l (.derived stripped alias labels true) k)}}

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  if supplied : PLpgSQL.LocalValue.tablesOnly schema then
    match bound : Advanced.decodeCatalogJson schema with
    | .ok ts =>
      guard (!ts.isEmpty)
      let env ← (checkEnvironment .basicV37 ts []).toOption
      let .ok _ := RenderContract.inspectQuery (surrounding q) | none
      let ⟨(cols,issue),h⟩ ← derive? ts q
      return ⟨ts,supplied,bound,env.down,cols,issue,h⟩
    | .error _ => none
  else none

end SQLean.SuppliedRelation
