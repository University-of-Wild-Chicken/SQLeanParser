import SQLean.InitialCatalog.SystemRelations
import SQLean.SelectContract.LiteralInput

/-! Stock Parse/Describe judgments. Inferred parameters are numbered from one
and have one type throughout the statement. A failed premise has no verdict.
Nothing in this judgment evaluates a function, locks a row or runs a query. -/
namespace SQLean.InitialCatalog.PreparedQueries
open Advanced SelectContract

def profileName := "sqlean-pg16-initial-describe-v0.1"

structure Field where
  column : OutputColumn
  domain : Option Name := none
  system : Bool := false

abbrev Row := List Field
abbrev Ranges := List (Name × Row)
abbrev Params := List (Nat × ScalarType)
private abbrev Check := StateT Params Option

private def field (t : ScalarType) (nullable := true) : Field :=
  ⟨⟨"",⟨t,nullable⟩,t.defaultCollation⟩,none,false⟩

private def Field.base (f : Field) := f.column.type.base
private def rename (f : Field) (n : Name) : Field :=
  { f with column := { f.column with name := n }, system := false }

private def unique (ns : List Name) :=
  ns.all TableNamespace.idOK && ns.eraseDups.length == ns.length

private def parameter (i : Nat) (t : ScalarType) : Check Field := do
  guard (0 < i && i ≤ 65535)
  match (← get).lookup i with
  | some prior => guard (prior == t)
  | none => modify ((i,t) :: ·)
  return field t

private def stock : List SystemRelations.Descriptor :=
  (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ SystemRelations.descriptors

private def relation (ctes : Ranges) (ns : Option Name) (n : Name) : Option Row := do
  if ns.isNone then
    if let some row := ctes.lookup n then return row
  let info := ns == some "information_schema"
  guard (info || ns.all (· == "pg_catalog"))
  let d ← (if info then SystemRelations.informationViews else stock).find? (·.name == n)
  let cols := d.fields.map fun f =>
    let domain := if info && ["sql_identifier","character_data","yes_or_no","cardinal_number","time_stamp"].contains f.typname
      then some f.typname else none
    Field.mk ⟨f.name,⟨f.base,f.nullable⟩,f.collation⟩ domain false
  if d.kind != "r" then return cols
  return cols ++ [{ rename (field (.catalogAtom .oid) false) "tableoid" with system := true }]

private def resolve (ranges : Ranges) (a : Option Name) (n : Name) : Option Field := do
  let [f] := ranges.flatMap (fun (k,r) =>
      if a.all (· == k) then r.filter (·.column.name == n) else []) | none
  return f

private def textLike (t : ScalarType) := [.name,.text,.varchar []].contains t

private def comparison (a b : ScalarType) (rhs : Advanced.Expr) : Bool :=
  (a == b && [.int32,.int64,.bool,.text,.name,.catalogAtom .internalChar,.catalogAtom .oid].contains a) ||
    (textLike a && textLike b) ||
    (a == .catalogAtom .internalChar && (rhs matches .literal (.text _))) ||
    (a == .catalogAtom .regproc && b == .catalogAtom .oid) ||
    ([.catalogAtom .oid,.int64,.numeric []].contains a && b == .int32)

private def binaryType (op : BinOp) (a b : ScalarType) (rhs : Advanced.Expr) : Option ScalarType :=
  match op, a, b with
  | .and, .bool, .bool => some .bool
  | .add, .int32, .int32 => some .int32
  | .add, .timestampTZ [], .interval [] => some (.timestampTZ [])
  | .mul, .int32, .numeric [] | .div, .numeric [], .int64 => some (.numeric [])
  | _, _, _ =>
    if [.eq,.ne,.lt,.le,.gt,.ge].contains op && comparison a b rhs then some .bool else none

private def signature (n : Name) (ts : List ScalarType) : Option ScalarType :=
  match n,ts with
  | "current_schema",[] | "current_database",[] => some .name
  | "current_schemas",[.bool] => some (.array .name)
  | "version",[] => some .text
  | "now",[] => some (.timestampTZ [])
  | "inet_client_addr",[] | "inet_server_addr",[] => some (.catalogAtom .inet)
  | "inet_client_port",[] | "inet_server_port",[] | "pg_backend_pid",[] => some .int32
  | "pg_column_size",[.jsonb] | "length",[.text] => some .int32
  | "pg_notify",[.text,.text] | "pg_advisory_xact_lock",[.int64] => some (.catalogAtom .voidResult)
  | "pg_terminate_backend",[.int32] => some .bool
  | "quote_ident",[.name] | "left",[.name,.int32] | "to_char",[.date,.text]
  | "pg_size_pretty",[.int64] | "concat",[.text,.text,.text] => some .text
  | "round",[.numeric [],.int32] => some (.numeric [])
  | _,_ => none

private def castParameter : TypeName → Option ScalarType
  | .bool => some .bool
  | .text => some .text
  | .bigInt => some .int64
  | .array .text => some (.array .text)
  | .array .bigInt => some (.array .int64)
  | .array .uuid => some (.array .uuid)
  | .array (.named none "timestamptz") => some (.array (.timestampTZ []))
  | _ => none

private def idPath : Advanced.Expr → Bool
  | .concat (.concat (.call ["quote_ident"] [_]) (.literal (.text "."))) (.call ["quote_ident"] [_]) => true
  | _ => false

private abbrev Subquery := Advanced.Query → Check Row

private def scalar (nested : Subquery) (ranges : Ranges) : Nat → Advanced.Expr → Check Field
  | 0,_ => failure
  | fuel+1,e => do
    let infer := scalar nested ranges fuel
    let typeOf := fun arg => Field.base <$> infer arg
    match e with
    | .column a n none => liftM (resolve ranges a n)
    | .contextValue .currentSchema | .contextValue .currentUser | .contextValue .sessionUser =>
      return field .name
    | .literal (.bool _) => return field .bool false
    | .literal (.text _) => return field .text false
    | .literal (.int n) =>
      guard (0 ≤ n && n ≤ 2147483647)
      return field .int32 false
    | .cast (.parameter (.numbered i)) ⟨t,[]⟩ => parameter i (← liftM (castParameter t))
    | .cast (.literal (.text raw)) ⟨.jsonb,[]⟩ =>
      guard (LiteralInput.classify .jsonb raw == .accepted)
      return field .jsonb false
    | .cast (.literal (.text raw)) ⟨.interval,[]⟩ =>
      guard (LiteralInput.classify (.interval []) raw == .accepted)
      return field (.interval []) false
    | .cast a ⟨.date,[]⟩ =>
      guard ((← typeOf a) == .timestampTZ [])
      return field .date
    | .cast a ⟨.numeric,[]⟩ =>
      guard ((← typeOf a) == .int64)
      return field (.numeric [])
    | .cast a ⟨.text,[]⟩ =>
      guard (textLike (← typeOf a))
      return field .text
    | .binary op a b =>
      let x ← typeOf a
      let y ← match b with
        | .parameter (.numbered i) => do
          guard ([.eq,.lt,.gt,.ne].contains op && [.name,.catalogAtom .internalChar].contains x)
          -- Once fixed, the parameter is a typed operand. The cross-type
          -- equality uses the preexisting type and does not rebind its OID.
          if let some prior := (← get).lookup i then
            guard (prior == x || (op == .eq && [.name,.catalogAtom .internalChar].contains prior))
            pure prior
          else
            pure (← parameter i x).base
        | _ => typeOf b
      if op == .eq && (b matches .parameter _) then return field .bool
      return field (← liftM (binaryType op x y b))
    | .unary .not a =>
      guard ((← typeOf a) == .bool)
      return field .bool
    | .distinctFrom a b _ =>
      guard (comparison (← typeOf a) (← typeOf b) b)
      return field .bool false
    | .concat a b =>
      let x ← typeOf a
      let y ← typeOf b
      if x == .jsonb && y == .jsonb then return field .jsonb
      guard (textLike x && textLike y)
      return field .text
    | .pattern a b _ | .regex a b _ _ =>
      guard (textLike (← typeOf a))
      match b with
      | .parameter (.numbered i) => discard (parameter i .text)
      | .literal (.text _) => pure ()
      | _ => failure
      return field .bool
    | .substring .from [a,b] =>
      guard (textLike (← typeOf a) && (← typeOf b) == .int32)
      return field .text
    | .nullIf a b =>
      guard ((← typeOf a) == .int64 && (← typeOf b) == .int32)
      return field .int64
    | .inList a bs =>
      guard ((← typeOf a) == .name && !bs.isEmpty && bs.all (· matches .literal (.text _)))
      return field .bool
    | .caseExpr none [(p,.literal (.bool _))] (some (.literal (.bool _))) =>
      guard ((← typeOf p) == .bool)
      return field .bool false
    | .coalesce [a,b] =>
      guard ((← typeOf a) == .text && (← typeOf b) == .name)
      return field .text
    | .call ["pg_advisory_xact_lock"] [.parameter (.numbered i)] =>
      discard (parameter i .int64)
      return field (.catalogAtom .voidResult)
    | .call [n] [arg] =>
      let t ← typeOf arg
      if ["pg_relation_size","pg_total_relation_size"].contains n then
        guard (t == .text && idPath arg)
        return field .int64
      return field (← liftM (signature n [t]))
    | .call [n] args =>
      let ts ← args.mapM typeOf
      return field (← liftM (signature n ts))
    | .namedCall ["jsonb_set_lax"] [.positional (.literal (.text raw)),
        .positional (.literal (.text path)), .positional .null,
        .named "null_value_treatment" (.literal (.text _)) _] =>
      guard (LiteralInput.classify .jsonb raw == .accepted &&
        LiteralInput.classify (.array .text) path == .accepted)
      return field .jsonb
    | .exists q =>
      discard (nested q)
      return field .bool false
    | .scalarQuery q =>
      let [f] ← nested q | failure
      return { f with column := { f.column with type := ⟨f.base,true⟩ } }
    | _ => failure

private def noSubqueries : Subquery := fun _ => failure

private def source (ctes : Ranges) : Nat → Advanced.From → Check Ranges
  | _, .table n a [] ns => do
    guard (TableNamespace.idOK n && a.all TableNamespace.idOK)
    let cols ← liftM (relation ctes ns n)
    return [(a.getD n,cols)]
  | fuel+1,.join k l r cond => do
    let left ← source ctes fuel l
    let right ← source ctes fuel r
    let scope := left ++ right
    guard (unique (scope.map Prod.fst))
    match k,cond with
    | .cross,.none | .cross,.comma => return scope
    | .inner,.on e | .left,.on e =>
      guard ((← scalar noSubqueries scope 128 e).base == .bool)
      if k == .inner then return scope
      return left ++ right.map fun (n,row) => (n,row.map fun f =>
        { f with column := { f.column with type := ⟨f.base,true⟩ } })
    | _,_ => failure
  | _,_ => failure

private def aggregateItem : Advanced.SelectItem → Bool
  | .expression .countAll _ | .expression (.aggregate ..) _
  | .expression (.cast (.aggregate ..) _) _ => true
  | _ => false

private def aggregate (ranges : Ranges) : Advanced.Expr → Check Field
  | .countAll => pure (field .int64 false)
  | .aggregate .count (.column a n none) false => do
    guard ((resolve ranges a n).isSome)
    return field .int64 false
  | .aggregate .min (.column a n none) false => do
    guard ((resolve ranges a n).any (·.base == .int32))
    return field .int32
  | .cast (.aggregate .min (.column a n none) false) ⟨.name,[]⟩ => do
    guard ((resolve ranges a n).any (·.base == .name))
    return field .name
  | _ => failure

private def orderable (f : Field) :=
  [.int32,.int64,.numeric [],.text,.name,.catalogAtom .oid].contains f.base

private def order (ranges : Ranges) (s : Advanced.Select) (grouped : Bool)
    (out : Row) (term : Advanced.OrderBy) : Option Field := do
  guard (term.direction matches .basic _)
  match term.expr with
  | .literal (.int i) =>
    guard (i > 0)
    out[i-1]?
  | .column a n none =>
    if a.isNone then
      let hits := out.filter (·.column.name == n)
      if !hits.isEmpty then
        let [f] := hits | none
        return f
    guard (!s.distinct && (!grouped || s.groupBy.contains term.expr))
    resolve ranges a n
  | _ => none

private def selectRow (ctes outer : Ranges) (child : Ranges → Subquery)
    (s : Advanced.Select) (terms : List Advanced.OrderBy) : Check Row := do
  guard (!s.items.isEmpty && s.distinctOn.isEmpty)
  let localRanges ← match s.source with
    | some src => source ctes 64 src
    | none => pure []
  let ranges := localRanges ++ outer
  guard (unique (ranges.map Prod.fst))
  let grouped := !s.groupBy.isEmpty || s.having.isSome || s.items.any aggregateItem
  let infer := scalar (child ranges) ranges 128
  for e in s.groupBy do
    let .column (some a) n none := e | failure
    guard ((resolve localRanges (some a) n).any orderable)
  let mut out := []
  let mut hasUnnest := false
  for item in s.items do
    match item with
    | .all none none =>
      guard (!grouped && !localRanges.isEmpty && !s.distinct)
      out := out ++ localRanges.flatMap (fun p => p.2.filter (!·.system))
    | .expression e alias =>
      guard (alias.all TableNamespace.idOK && (alias.isSome || !labelNeedsSubquery e))
      let f ← if aggregateItem item then aggregate localRanges e
        else if let .call ["unnest"] [arg] := e then do
          guard (!grouped && arg matches .cast (.parameter _) _)
          let .array t := (← infer arg).base | failure
          pure (field t)
        else do
          guard (!grouped || s.groupBy.contains e)
          infer e
      if e matches .call ["unnest"] _ then hasUnnest := true
      if s.distinct then guard (orderable f)
      let label := match e with
        | .countAll => alias.getD "count"
        | .aggregate fn .. | .cast (.aggregate fn ..) _ => alias.getD (AggregateContract.name fn)
        | _ => outputName e alias
      out := out ++ [rename f label]
    | _ => failure
  -- transformSelectStmt transforms the target list before WHERE.
  -- A shared Param is fixed by its first occurrence, including when the
  -- other comparison uses the name/"char" cross-type equality operator.
  if let some e := s.whereClause then guard ((← infer e).base == .bool)
  if let some e := s.having then
    let .binary .eq (.filteredAggregate .countAll p) (.scalarQuery q) := e | failure
    guard ((← scalar noSubqueries localRanges 128 p).base == .bool)
    -- Only grouped keys are visible as qualified references in this subquery.
    let keys := localRanges.map fun (a,fs) => (a,fs.filter fun f =>
      s.groupBy.contains (.column (some a) f.column.name none))
    let .select inner := q.body | failure
    let some (.table _ _ [] _) := inner.source | failure
    let some (.binary .eq (.column (some _) _ none) (.column (some _) _ none)) := inner.whereClause | failure
    guard (inner.items == [.expression .countAll none] && q.orderBy.isEmpty &&
      inner.groupBy.isEmpty && inner.having.isNone)
    let [c] ← child keys q | failure
    guard (c.base == .int64)
  for term in terms do
    guard ((order ranges s grouped out term).any orderable)
  if hasUnnest && s.items.length > 1 then
    out := out.map fun f => { f with column := { f.column with type := ⟨f.base,true⟩ } }
  return out

private def simple (q : Advanced.Query) :=
  q.ctes.isEmpty && !q.recursive && q.limit.isNone && q.offset.isNone && q.locking.isEmpty

private def body (ctes outer : Ranges) : Nat → Subquery
  | 0,_ => failure
  | k+1,q => do
    guard (simple q)
    match q.body with
    | .select s => selectRow ctes outer (fun env => body ctes env k) s q.orderBy
    | .set .union true l r =>
      guard (q.orderBy.isEmpty)
      let a ← body ctes outer k l
      let b ← body ctes outer k r
      guard (a.length == b.length && (a ++ b).all (fun f =>
        f.base == .text && f.domain.isNone && f.column.collation == ScalarType.text.defaultCollation))
      return a.map fun f => rename (field .text) f.column.name
    | _ => failure

private def bind (c : Advanced.CTE) (fs : Row) : Option Row := do
  guard (c.columns.length ≤ fs.length)
  let row := fs.zipIdx.map fun (f,i) => rename f (c.columns[i]?.getD f.column.name)
  guard (unique (row.map (·.column.name)))
  return row

/-- For a linear UNION, start the recursive term with the anchored row.
Require one direct self-reference, no nested reads, and exact int4 columns. -/
private def recursiveRow (c : Advanced.CTE) : Check Row := do
  let .set .union _ l r := c.query.body | failure
  guard (simple c.query && c.query.orderBy.isEmpty && l.orderBy.isEmpty && r.orderBy.isEmpty)
  let .select start := l.body | failure
  let .select step := r.body | failure
  guard (start.source.isNone && start.whereClause.isNone && start.items.all
    (· matches .expression (.literal (.int _)) _))
  guard (step.source == some (.table c.name none [] none) && !step.distinct &&
    step.groupBy.isEmpty && step.having.isNone && step.items.all
      (· matches .expression (.binary .add (.column ..) (.literal (.int _))) _
        | .expression (.column ..) _) &&
    step.whereClause.any (· matches .binary .lt (.column ..) (.literal (.int _))))
  let row ← liftM (bind c (← body [] [] 64 l))
  let stepRow ← body [(c.name,row)] [] 64 r
  guard (stepRow.length == row.length && (row ++ stepRow).all (·.base == .int32))
  return row

private def query (q : Advanced.Query) : Check Row := do
  guard (unique (q.ctes.map (·.name)) && (!q.recursive || q.ctes.length == 1))
  let mut ctes := []
  for c in q.ctes do
    guard (c.options == {} && !relationNames.contains c.name)
    let row ← if q.recursive then recursiveRow c else do
      let fields ← body ctes [] 64 c.query
      liftM (bind c fields)
    ctes := (c.name,row) :: ctes
  body ctes [] 64 { q with ctes := [], recursive := false }

private def paramArg : Advanced.Expr → Bool
  | .parameter (.numbered i) => i > 0 && i ≤ 65535
  | _ => false

private def absentSource (visible : List Name) (q : Advanced.Query) : Option QueryLookup.Error := do
  guard (q.ctes.isEmpty)
  let .select s := q.body | none
  let some (.table n _ [] none) := s.source | none
  guard (TableNamespace.idOK n && !relationNames.contains n && !visible.contains n)
  return .noRelation n

private def firstArgumentError (args : List Advanced.Expr) : Option QueryLookup.Error := do
  for arg in args do
    let .scalarQuery sub := arg | none
    if let some error := absentSource [] sub then return error
    let some ([_],[]) := (query sub).run [] | none
  none

private def firstCTEError (w : Advanced.WithStatement) : Option QueryLookup.Error := do
  guard (!w.recursive && unique (w.bindings.map (·.name)))
  let first :: rest := w.bindings | none
  let .query q := first.body | none
  guard (first.columns.isEmpty && simple q)
  let .select s := q.body | none
  if let some (_,_) := (query q).run [] then
    let second :: _ := rest | none
    let .query next := second.body | none
    absentSource [first.name] next
  else
    guard (s.source.isNone && s.distinctOn.isEmpty)
    let mut prior := []
    for item in s.items do
      if let .expression (.call ["unnest"] [.cast (.cast arg ⟨.array .text,[]⟩)
          ⟨.array (.named none n),[]⟩]) _ := item then
        guard (paramArg arg && TableNamespace.idOK n && hasType? none n == some false)
        let some (_,ps) := (query { body := .select { items := prior } }).run [] | none
        let .parameter (.numbered i) := arg | none
        guard ((ps.lookup i).all (· == .array .text))
        return .noType n
      guard (item matches .expression (.call ["unnest"] [.cast (.parameter _) _]) _)
      prior := prior ++ [item]
    none

private def refutation (s : Advanced.Statement) : Option QueryLookup.Error := do
  match s with
  | .withStatement w => firstCTEError w
  | .procedureCall c =>
    guard (!c.variadic && c.modifier == .ordinary && c.orderBy.isEmpty &&
      unique (c.namedArguments.map (·.2.1)) && c.arguments.length ≤ 100)
    if let .call [ns,_] [.literal (.text _)] :: _ := c.arguments then
      guard (unknownSchema ns)
      return .noSchema ns
    guard (!c.arguments.isEmpty && c.arguments.all paramArg)
    QueryLookup.callFailure (c.schema.toList ++ [c.name]) c.arguments (!c.namedArguments.isEmpty)
  | .query q =>
    guard (simple q)
    let .select s := q.body | none
    guard (s.source.isNone && s.distinctOn.isEmpty)
    let [.expression e _] := s.items | none
    match e with
    | .namedCall path args =>
      let pairs ← args.mapM fun arg => do
        let .named n a _ := arg | none
        guard (paramArg a)
        return (n,a)
      guard (unique (pairs.map Prod.fst))
      QueryLookup.callFailure path (pairs.map Prod.snd) true
    | .call [_] args => firstArgumentError args
    | _ => none
  | _ => none

structure Description where
  row : Row
  parameters : List ScalarType

private def analyze (s : Advanced.Statement) : Option (Except QueryLookup.Error Description) := do
  if let some err := refutation s then return .error err
  let .query q := s | none
  let (row,ps) ← (query q).run []
  -- Holes in the parameter vector require a caller-supplied type environment.
  let ts ← (List.range ps.length).mapM (fun i => ps.lookup (i+1))
  return .ok ⟨row,ts⟩

structure Certificate (s : Advanced.Statement) where
  result : Except QueryLookup.Error Description
  checked : analyze s = some result

def check? (s : Advanced.Statement) : Option (Certificate s) :=
  match h : analyze s with
  | some result => some ⟨result,h⟩
  | none => none

end SQLean.InitialCatalog.PreparedQueries
