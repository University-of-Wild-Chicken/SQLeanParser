import SQLean.InitialCatalog.Functions
import SQLean.InitialCatalog.Query
import SQLean.AggregateContract.Checker
import SQLean.SelectContract.StockOperators

/-!
Static name resolution and descriptor inference in the initial PostgreSQL
catalog. No query is evaluated. In particular, resolving nested function
signatures cannot establish permission to change replication slots.
-/
namespace SQLean.InitialCatalog.QueryObligations
open Advanced SelectContract

def profileName := "sqlean-pg16-query-analysis-v0.1"

def conditions := [
  "Fresh PostgreSQL 16.15 database, empty public schema, default search path and UTF8 encoding. Only stock types, operators, aggregates and functions are visible.",
  "Parse analysis and result description only. No function is invoked. Permissions, runtime effects, data availability and recursion termination are outside this judgment."]

private def top (items : List Advanced.SelectItem) : Advanced.Query :=
  {body := .select {items}}

private def single (e : Advanced.Expr) (label : Option Name := none) : Advanced.Query :=
  top [.expression e label]

/-- PostgreSQL processes the first range of the anchor before resolving
target expressions, step joins or the outer aggregate. Keep both of the
recursive-reference conditions that must hold before entering the anchor. -/
structure MissingAnchor (q : Advanced.Query) where
  cte : Advanced.CTE
  sole : q.ctes = [cte]
  recursive : q.recursive = true
  plain : cte.options = {}
  all : Bool
  left : Advanced.Query
  right : Advanced.Query
  shape : cte.query = {body := .set .union all left right}
  free : (recursiveReferences cte.name false false left).count = 0
  step : recursiveReferences cte.name false true right = ⟨1,true⟩
  selection : Advanced.Select
  anchor : left = {body := .select selection}
  relation : Name
  fromTable : selection.source = some (.table relation)
  absent : QueryLookup.relation none relation = some (.noRelation relation)

theorem MissingAnchor.noDerivation {q} (proof : MissingAnchor q) (p : Profile)
    (catalog : Advanced.Catalog) (params : SelectContract.ParameterEnv)
    (missing : ∀ t ∈ catalog, t.matchesReference proof.relation none ≠ true)
    (output uses) : ¬ QueryValid p catalog params [] proof.left output uses := by
  rw [proof.anchor]
  intro valid
  cases valid with
  | recursiveWith nonempty => exact nonempty rfl
  | basic _ defs source =>
    cases defs
    rw [proof.fromTable] at source
    cases source with
    | table _ present matched => exact missing _ present matched
    | cte found => simp [CTEEnv.lookup] at found

private def anchor? (q : Advanced.Query) : Option (MissingAnchor q) := do
  guard (q.locking.isEmpty && (q.body matches .select _))
  match sole : q.ctes, recursive : q.recursive with
  | [c],true =>
    guard (TableNamespace.idOK c.name && c.columns.all TableNamespace.idOK && c.columns.Nodup)
    if plain : c.options = {} then
      match shape : c.query with
      | ⟨.set .union all left right,[],false,[],none,none,[],false⟩ =>
        guard (right.ctes.isEmpty && right.locking.isEmpty && !right.recursive &&
          right.orderBy.isEmpty && right.limit.isNone && right.offset.isNone)
        let .select stepSelect := right.body | none
        let some (.join .inner (.table self ..) (.table other ..) (.on _)) := stepSelect.source | none
        guard (self == c.name && other != c.name)
        match free : (recursiveReferences c.name false false left).count,
            step : recursiveReferences c.name false true right with
        | 0,⟨1,true⟩ =>
          match anchor : left with
          | ⟨.select s,[],false,[],none,none,[],false⟩ =>
            match source : s.source with
            | some (.table n none [] none) =>
              match found : QueryLookup.relation none n with
              | some (.noRelation name) =>
                if same : name = n then return ⟨c,sole,recursive,plain,all,left,right,shape,
                  free,step,s,anchor,n,source,same ▸ found⟩
                else none
              | _ => none
            | _ => none
          | _ => none
        | _,_ => none
      | _ => none
    else none
  | _,_ => none

/-- In SQL proper @key is the prefix operator applied to a column,
even where a client-side template treats the same text as a parameter. -/
structure UnboundOperand (q : Advanced.Query) where
  path : List Name
  column : Name
  alias : Option Name
  shape : q = single (.call path [.pgScalar .absolute [.column none column none]]) alias
  absent : ∀ col, ¬ Resolves .empty none column col

private def operand? (q : Advanced.Query) : Option (UnboundOperand q) := do
  match shape : q with
  | ⟨.select ⟨[.expression (.call path [.pgScalar .absolute [.column none n none]]) label],
      none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    let fn ← builtinName path
    guard (routineNames.contains fn && TableNamespace.idOK n)
    return ⟨path,n,label,shape,by intro col; simp [Resolves,Scope.columns,Scope.empty]⟩
  | _ => none

/-- All stock binary % candidates have scalar numeric arguments. An
unknown string leaves each target available, while an array on either
side eliminates every candidate before its input conversion can run. -/
private def possible (args : List ScalarInput) (p : FunctionOverload) : Bool :=
  args.length == p.inputs.length && (args.zip p.inputs).all (fun (a,t) => acceptsInput a t)

private abbrev TypedExpr (e : Advanced.Expr) :=
  CompleteExprCertificateCore NoSubqueries [] .basicV37 [] .empty e

structure MissingModulo (q : Advanced.Query) where
  left : Advanced.Expr
  right : Advanced.Expr
  alias : Option Name
  shape : q = single (.binary .mod left right) alias
  a : TypedExpr left
  b : TypedExpr right
  excluded : ∀ f ∈ exactOperatorCatalog "%",
    possible [scalarInput left a.type,scalarInput right b.type] f = false

private def nullArray : Advanced.Expr → Bool
  | .cast .null ⟨.array el,[]⟩ =>
    [TypeName.int,.smallInt,.bigInt,.text,.bool].contains el
  | _ => false

private def stringInput : Advanced.Expr → Bool
  | .literal (.text _) | .null => true
  | _ => false

private def modulo? (q : Advanced.Query) : Option (MissingModulo q) := do
  match shape : q with
  | ⟨.select ⟨[.expression (.binary .mod l r) label],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ =>
    guard ((nullArray l && stringInput r) || (stringInput l && nullArray r))
    let a ← (checkCompleteExpr 256 .basicV37 [] .empty l).toOption
    let b ← (checkCompleteExpr 256 .basicV37 [] .empty r).toOption
    if noneFit : ∀ f ∈ exactOperatorCatalog "%",
        possible [scalarInput l a.type,scalarInput r b.type] f = false then
      return ⟨l,r,label,shape,a,b,noneFit⟩
    else none
  | _ => none

/-- With only an unknown argument the string category wins. Within
that category the preferred type is text. Both MIN and MAX have the
text and bpchar overloads in the pinned stock aggregate catalog. -/
private def stringExtrema : List FunctionOverload :=
  [⟨[.text],.text⟩,⟨[.char []],.char []⟩]

theorem unknownExtremum (nullable : Bool) :
    resolveOverload stringExtrema [.unknown nullable] = some ⟨[.text],.text⟩ := by
  cases nullable <;> decide

inductive BindsText : List Advanced.SelectItem → List Advanced.SelectItem → Prop where
  | nil : BindsText [] []
  | next (eligible : fn = AggregateFn.min ∨ fn = .max)
      (unknown : stringInput arg = true)
      (chosen : resolveOverload stringExtrema [.unknown (arg == .null)] = some ⟨[.text],.text⟩)
      (tail : BindsText xs ys) :
      BindsText (.expression (.aggregate fn arg distinct) label :: xs)
        (.expression (.aggregate fn (.cast arg ⟨.text,[]⟩) distinct) label :: ys)

theorem BindsText.width {xs ys} (h : BindsText xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | next _ _ _ _ ih => simp [ih]

private def textItems? : (xs : List Advanced.SelectItem) → Option {ys // BindsText xs ys}
  | [] => some ⟨[],.nil⟩
  | .expression (.aggregate fn arg _) label :: xs => do
    guard (label.all TableNamespace.idOK)
    if eligible : fn = AggregateFn.min ∨ fn = .max then
      if unknown : stringInput arg = true then
        let ⟨_,tail⟩ ← textItems? xs
        return ⟨_,.next eligible unknown (unknownExtremum _) tail⟩
      else none
    else none
  | _ => none

structure TextExtrema (q : Advanced.Query) where
  written : List Advanced.SelectItem
  shape : q = top written
  expanded : List Advanced.SelectItem
  arguments : BindsText written expanded
  checked : AggregateContract.Certificate .basicV37 [] [] (top expanded)

private def text? (q : Advanced.Query) : Option (TextExtrema q) := do
  match shape : q with
  | ⟨.select ⟨items,none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (!items.isEmpty && items.length ≤ 1664)
    let ⟨targets,proof⟩ ← textItems? items
    return ⟨items,shape,targets,proof,← (AggregateContract.check .basicV37 [] [] (top targets)).toOption⟩
  | _ => none

/-- A Boolean expression used as a DISTINCT ON key can be an extra sort
target with no visible result column. Restrict projections to source-free
Boolean literals so the check cannot skip a subquery or a parameter. -/
private def booleanItem : Advanced.SelectItem → Bool
  | .expression (.literal (.bool _)) alias => alias.all TableNamespace.idOK
  | _ => false

private def distinct (items : List Advanced.SelectItem) (b : Bool) : Advanced.Query :=
  {body := .select {items, distinctOn := [.unary .not (.literal (.bool b))]}}

structure BooleanDistinct (q : Advanced.Query) where
  items : List Advanced.SelectItem
  value : Bool
  shape : q = distinct items value
  constants : items.all booleanItem = true
  key : TypedExpr (.unary .not (.literal (.bool value)))
  resolved : key.type = some ⟨.bool,false⟩
  comparable : ScalarType.bool.orderable = true
  projection : SelectContract.Certificate .basicV37 [] [] (top items)

private def distinct? (q : Advanced.Query) : Option (BooleanDistinct q) := do
  match shape : q with
  | ⟨.select ⟨items,none,none,[],none,false,[.unary .not (.literal (.bool b))]⟩,
      [],false,[],none,none,[],false⟩ =>
    guard (!items.isEmpty && items.length < 1664)
    if constants : items.all booleanItem = true then
      let key ← (checkCompleteExpr 256 .basicV37 [] .empty (.unary .not (.literal (.bool b)))).toOption
      match t : key.type with
      | some ⟨.bool,false⟩ =>
        let checked ← (checkQuery .basicV37 [] [] (top items)).toOption
        return ⟨items,b,shape,constants,key,t,rfl,checked⟩
      | _ => none
    else none
  | _ => none

/-- Only a unique stock signature for a name plus log position call
is considered. The nested scalar must itself resolve to pg_lsn, without
a set expansion. Construct the range using the OUT field names and OIDs,
then let the ordinary projection judgment bind every target. -/
private def slotSignature? (path : List Name) : Option FunctionInventory.Signature := do
  let name ← builtinName path
  let [p] := FunctionInventory.signatures.filter (fun p => p.name == name) | none
  guard (p.inputs == [19,3220] && p.defaults == 0 && !p.variadicText && !p.returnsSet &&
    p.result == 2249 && !p.outputs.isEmpty)
  return p

private def slotScope? (p : FunctionInventory.Signature) (alias : Option Name) (cols : List Name)
    (ord : Bool) : Option Scope := do
  guard (alias.all TableNamespace.idOK && cols.all TableNamespace.idOK)
  let fields ← p.outputs.mapM fun (n,id) => do
    let t ← FunctionInventory.scalar id
    return (⟨n,⟨t,true⟩,t.defaultCollation⟩ : OutputColumn)
  let fields := if ord then fields ++ [⟨"ordinality",⟨.int64,false⟩,none⟩] else fields
  guard (decide (ColumnAliasesValid cols fields))
  return Scope.ofFunction (alias.getD p.name) alias.isSome (renameOutput cols fields)

private def field : Advanced.SelectItem → Bool
  | .expression (.column _ _ none) alias => alias.all TableNamespace.idOK
  | .all .. => true
  | _ => false

private def slotQuery (items : List Advanced.SelectItem) (outer : List Name) (slot : String)
    (inner : List Name) (alias : Option Name) (cols : List Name) (ord : Bool) : Advanced.Query :=
  {body := .select {items,source := some (.rangeFunction
    (.call outer [.literal (.text slot),.call inner []]) alias cols false ord)}}

structure SlotDescriptor (q : Advanced.Query) where
  items : List Advanced.SelectItem
  outer : List Name
  slot : String
  inner : List Name
  alias : Option Name
  cols : List Name
  ord : Bool
  shape : q = slotQuery items outer slot inner alias cols ord
  spelling : slot.utf8ByteSize ≤ 63
  producer : Functions.Certificate (single (.call inner []))
  scalar : producer.result.returnsSet = false
  position : producer.result.columns.map (fun col => col.type.base) = [.catalogAtom .pgLsn]
  proc : FunctionInventory.Signature
  callee : slotSignature? outer = some proc
  scope : Scope
  fields : slotScope? proc alias cols ord = some scope
  projection : ItemsCertificateCore NoSubqueries [] .basicV37 [] scope items
  closed : projection.uses = []

private def slot? (q : Advanced.Query) : Option (SlotDescriptor q) := do
  match shape : q with
  | ⟨.select ⟨items,some (.rangeFunction (.call path [.literal (.text slot),.call child []])
        alias cols false ord),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    guard (!items.isEmpty && items.length < 512 && items.all field && !slot.contains (Char.ofNat 0))
    if spelling : slot.utf8ByteSize ≤ 63 then
      let producer ← Functions.check? (single (.call child []))
      match scalar : producer.result.returnsSet,
          position : producer.result.columns.map (fun col => col.type.base),
          callee : slotSignature? path with
      | false,[ScalarType.catalogAtom CatalogAtom.pgLsn],some p =>
        match fields : slotScope? p alias cols ord with
        | some scope =>
          let out ← (checkStoredItems 256 .basicV37 scope items).toOption
          guard (!out.output.isEmpty && out.output.length ≤ 1664)
          match closed : out.uses with
          | [] => return ⟨items,path,slot,child,alias,cols,ord,shape,spelling,producer,scalar,
              position,p,callee,scope,fields,out,closed⟩
          | _ => none
        | _ => none
      | _,_,_ => none
    else none
  | _ => none

/-- Failure branches retain the prerequisite that determines which
lookup PostgreSQL visits first. For a recursive self reference in the
anchor this is the recursion walk itself, before testing any relation. -/
inductive Boundary (q : Advanced.Query) where
  | selfReference (c : Advanced.CTE) (sole : q.ctes = [c])
      (recursive : q.recursive = true) (plain : c.options = {})
      (all : Bool) (s : Advanced.Select) (right : Advanced.Query)
      (shape : c.query = {body := .set .union all {body := .select s} right})
      (fromSelf : s.source = some (.table c.name))
      (forbidden : (recursiveReferences c.name false false {body := .select s}).permitted = false)
  | constantKey (items : List Advanced.SelectItem) (b : Bool)
      (shape : q = {body := .select {items,distinctOn := [.literal (.bool b)]}})
      (constants : items.all booleanItem = true)
      (syntaxClass : sortSyntax (.literal (.bool b)) = .otherConstant)
      (projection : SelectContract.Certificate .basicV37 [] [] (top items))
  | argument (items : List Advanced.SelectItem) (outer : List Name) (slot : String) (inner : List Name)
      (shape : q = slotQuery items outer slot inner none [] false)
      (p : FunctionInventory.Signature) (callee : slotSignature? outer = some p)
      (producer : Functions.Certificate (single (.call inner [])))
      (scalar : producer.result.returnsSet = false)
      (integer : producer.result.columns.map (fun col => col.type.base) = [.int32])
      (mismatch : implicitCast .int32 (.catalogAtom .pgLsn) = false)
  | field (n : Name) (outer : List Name) (slot : String) (inner : List Name)
      (shape : q = slotQuery [.expression (.column none n none)] outer slot inner none [] false)
      (spelling : slot.utf8ByteSize ≤ 63)
      (p : FunctionInventory.Signature) (callee : slotSignature? outer = some p)
      (producer : Functions.Certificate (single (.call inner [])))
      (scalar : producer.result.returnsSet = false)
      (position : producer.result.columns.map (fun col => col.type.base) = [.catalogAtom .pgLsn])
      (scope : Scope) (fields : slotScope? p none [] false = some scope)
      (notWhole : n ≠ p.name) (absent : scope.output.any (·.name == n) = false)

private def boundary? (q : Advanced.Query) : Option (Boundary q) := do
  match sole : q.ctes, recursive : q.recursive with
  | [c],true =>
    if plain : c.options = {} then
      match union : c.query with
      | ⟨.set .union all ⟨.select s,[],false,[],none,none,[],false⟩ right,[],false,[],none,none,[],false⟩ =>
        match source : s.source with
        | some (.table n none [] none) =>
          if same : n = c.name then
            match bad : (recursiveReferences c.name false false {body := .select s}).permitted with
            | false => return .selfReference c sole recursive plain all s right union (same ▸ source) bad
            | true => none
          else none
        | _ => none
      | _ => none
    else none
  | [],false =>
    match shape : q with
    | ⟨.select ⟨items,none,none,[],none,false,[.literal (.bool b)]⟩,[],false,[],none,none,[],false⟩ =>
      guard (!items.isEmpty && items.length < 1664)
      if constants : items.all booleanItem = true then
        return .constantKey items b shape constants rfl (← (checkQuery .basicV37 [] [] (top items)).toOption)
      else none
    | ⟨.select ⟨items,some (.rangeFunction (.call path [.literal (.text slot),.call child []])
          none [] false false),none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      guard (!items.isEmpty && items.all field && !slot.contains (Char.ofNat 0))
      let producer ← Functions.check? (single (.call child []))
      match scalar : producer.result.returnsSet,
          ty : producer.result.columns.map (fun col => col.type.base),
          callee : slotSignature? path with
      | false,[ScalarType.int32],some p => return .argument items path slot child shape p callee producer scalar ty rfl
      | false,[ScalarType.catalogAtom CatalogAtom.pgLsn],some p =>
        if spelling : slot.utf8ByteSize ≤ 63 then
          match selected : items with
          | [.expression (.column none n none) none] =>
            match fields : slotScope? p none [] false with
            | some scope =>
              if notWhole : n ≠ p.name then
                match missing : scope.output.any (·.name == n) with
                | false => return (.field n path slot child (selected ▸ shape) spelling p callee producer
                    scalar ty scope fields notWhole missing)
                | true => none
              else none
            | none => none
          | _ => none
        else none
      | _,_,_ => none
    | _ => none
  | _,_ => none

inductive Certificate (q : Advanced.Query) where
  | boundary (w : Boundary q)
  | seed (w : MissingAnchor q)
  | column (w : UnboundOperand q)
  | remainder (w : MissingModulo q)
  | extrema (w : TextExtrema q)
  | distinctOn (w : BooleanDistinct q)
  | tableCall (w : SlotDescriptor q)

def check? (q : Advanced.Query) : Option (Certificate q) :=
  (anchor? q).map .seed <|> (operand? q).map .column <|> (modulo? q).map .remainder <|>
  (text? q).map .extrema <|> (distinct? q).map .distinctOn <|> (slot? q).map .tableCall <|>
  (boundary? q).map .boundary

def Certificate.reason {q} : Certificate q → String
  | .boundary (.selfReference ..) => "aggregate_query"
  | .boundary (.constantKey ..) => "distinct_on"
  | .boundary (.argument ..) => "table_function_descriptor"
  | .boundary (.field ..) => "function_signature"
  | .seed _ => "aggregate_query"
  | .column _ => "backend_arguments"
  | .remainder _ => "unknown_string_context"
  | .extrema _ => "aggregate_comparison"
  | .distinctOn _ => "distinct_on"
  | .tableCall _ => "function_signature"

def Certificate.rule {q} : Certificate q → String
  | .boundary (.selfReference ..) => "recursive-self"
  | .boundary (.constantKey ..) => "constant-distinct"
  | .boundary (.argument ..) => "nested-argument"
  | .boundary (.field ..) => "missing-out-field"
  | .seed _ => "recursive-anchor"
  | .column _ => "unbound-operand"
  | .remainder _ => "array-modulo"
  | .extrema _ => "text-extremum"
  | .distinctOn _ => "boolean-distinct"
  | .tableCall _ => "nested-table-call"

def Certificate.result {q} : Certificate q → Except (String × String) (List OutputColumn)
  | .boundary (.selfReference ..) => .error ("42P19","Recursive reference in the non-recursive term")
  | .boundary (.constantKey ..) => .error ("42601","Non-integer constant in DISTINCT ON")
  | .boundary (.argument ..) => .error ("42883","An integer position cannot bind the pg_lsn parameter")
  | .boundary (.field n ..) => .error ("42703",s!"Column '{n}' does not exist")
  | .seed w => .error ("42P01",(QueryLookup.Error.noRelation w.relation).detail)
  | .column w => .error ("42703",s!"Column '{w.column}' does not exist")
  | .remainder _ => .error ("42883",(QueryLookup.Error.noOperator "%").detail)
  | .extrema w => .ok w.checked.output
  | .distinctOn w => .ok w.projection.output
  | .tableCall w => .ok w.projection.output

end SQLean.InitialCatalog.QueryObligations
