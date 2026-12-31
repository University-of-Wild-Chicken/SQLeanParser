import SQLean.InitialCatalog.SystemRelations
import SQLean.InitialCatalog.Query
import SQLean.SelectContract.Recursion

/-! A scope derivation for stock PostgreSQL SELECTs.

Level numbers grow on entry to a nested SELECT. Qualified lookup stops at
the first matching range, even when an older range has the requested
column. A local aggregate consumes only its own level's free variables.
References through subqueries participate in both outer grouping and
aggregate ownership. Variables local to those subqueries are removed when
their own query level closes. Source, target and clause resolution retain first-error order. -/
namespace SQLean.InitialCatalog.QueryScopes
open Advanced SelectContract

def profileName := "sqlean-pg16-query-scopes-v0.1"

def conditions := ["The stock PostgreSQL 16.15 catalog, operator signatures and UTF8 collations are visible. Recursive and set-returning queries are checked through result description only. Row values and termination are external."]

private abbrev Check := Except (Option String)
private def outside : Check α := .error none
private def need (ok : Bool) : Check Unit := unless ok do throw none
private def reject (code : String) : Check α := .error (some code)
private def requireSome : Option α → Check α
  | none => outside
  | some a => .ok a

private def oid := ScalarType.catalogAtom .oid
private def charType := ScalarType.catalogAtom .internalChar
private def recordTy := ScalarType.catalogAtom .anonymousRecord

private def integral (t : ScalarType) := [.int32,.int64,.smallInt].contains t
private def textual (t : ScalarType) := [.text,.name].contains t
private def sortable (t : ScalarType) :=
  integral t || textual t || t == .bool || t == oid || t == charType

private abbrev Key := Nat × Name × Name
private abbrev Rows := List (Name × List OutputColumn)

private structure Frame where
  level : Nat
  rows : Rows
  blocked : List Name := []
  fromClause : Bool := false

private structure Context where
  here : Frame
  parents : List Frame := []

private def Context.stack (c : Context) := c.here :: c.parents

private structure Term where
  base : ScalarType
  nullable : Bool := true
  coll : Option CollationId := base.defaultCollation
  explicitColl : Bool := false
  unknown : Bool := false
  fields : List ScalarType := []
  fieldCollations : List (Option CollationId) := []
  label : Option Name := none
  /-- All variables not consumed by an aggregate. -/
  free : List Key := []
  /-- Variables that occur outside a nested SELECT. -/
  direct : List Key := []
  aggregates : List Nat := []
  returnsSet : Bool := false
  subquery : Bool := false

private def merge (ty : ScalarType) (args : List Term) : Term :=
  {base := ty, free := args.flatMap (·.free), direct := args.flatMap (·.direct),
    aggregates := args.flatMap (·.aggregates), returnsSet := args.any (·.returnsSet),
    subquery := args.any (·.subquery)}

private structure Projection where
  columns : List OutputColumn
  remote : List Key := []
  aggregates : List Nat := []
  hasAggregates : Bool := false

private def Projection.use (p : Projection) (ty : ScalarType) : Term :=
  {base := ty, free := p.remote, aggregates := p.aggregates, subquery := true}

private def containsColumn (rows : Rows) (name : Name) :=
  rows.any fun (_,cs) => cs.any (·.name == name)

private def systemName (name : Name) :=
  ["xmin","xmax","cmin","cmax","tableoid","ctid"].contains name

private def bind : List Frame → Option Name → Name → Check Term
  | [],q,n => do
    need (TableNamespace.idOK n && q.all TableNamespace.idOK && !systemName n)
    reject (if q.isSome then "42P01" else "42703")
  | frame :: rest,q,n => do
    need (TableNamespace.idOK n && q.all TableNamespace.idOK && !systemName n)
    let rows := frame.rows.filter fun r => q.all (· == r.1)
    let matchesHere := rows.flatMap fun (r,cols) => (cols.filter (·.name == n)).map (r,·)
    match matchesHere with
    | [(r,c)] =>
      if frame.blocked.contains r then return ← reject "42P10"
      let k := (frame.level,r,n)
      return {base := c.type.base, nullable := c.type.nullable, coll := c.collation, direct := [k], free := [k]}
    | [] =>
      if q.isSome && !rows.isEmpty then
        -- A registered routine or type may admit functional notation.
        need (!routineNames.contains n && !catalogNames.contains n)
        return ← reject "42703"
      if q.isNone then need (!rows.any (·.1 == n))
      bind rest q n
    | _ => reject "42702"

private def eqTypes (a b : ScalarType) :=
  (a == b && sortable a) || ([.int32,.smallInt,.int64,oid].contains a &&
    [.int32,.smallInt,.int64,oid].contains b) || (textual a && textual b)

private def compatible (a b : Term) :=
  eqTypes a.base b.base || (a.base == charType && b.unknown) || (b.base == charType && a.unknown)

private def simple (x : Term) := !x.returnsSet && x.aggregates.isEmpty
private def keyHere (level : Nat) (key : Key) := key.1 == level

private def aggregateResult (fn : AggregateFn) (arg : ScalarType) : Check ScalarType := do
  match fn with
  | .count => return .int64
  | .min | .max =>
    need (integral arg || textual arg)
    return if arg == .name then .text else arg
  | .sum =>
    need (integral arg)
    return if arg == .int64 then .numeric [] else .int64
  | .avg => need (integral arg); return .numeric []

private def aggregateLabel : AggregateFn → Name
  | .count => "count"
  | .min => "min"
  | .max => "max"
  | .avg => "avg"
  | .sum => "sum"

/-- An aggregate containing only outer variables belongs to their nearest
query level. Without any such variable the containing query owns it. -/
private def owner (current : Nat) (args : List Term) :=
  let levels := (args.flatMap (·.free)).map Prod.fst ++ args.flatMap (·.aggregates)
  match levels with
  | [] => current
  | x :: xs => xs.foldl max x

private def unconsumed (level : Nat) (args : List Term) : List Key :=
  (args.flatMap (·.free)).filter (!keyHere level ·)

private def aggregate (c : Context) (name : Name) (ty : ScalarType)
    (args : List Term) : Check Term := do
  need (args.all (!·.returnsSet))
  let level := owner c.here.level args
  -- Check the owner's expression context while transforming the call,
  -- before resolving later clauses of a lateral subquery.
  if c.parents.any (fun f => f.level == level && f.fromClause) then return ← reject "42803"
  let inner := args.flatMap (·.aggregates)
  if inner.contains level then return ← reject "42803"
  need (inner.isEmpty)
  return {base := ty, nullable := name != "count", label := some name, aggregates := [level],
          free := unconsumed level args}

/-- A variable bound by the aggregate's owner cannot escape it. -/
private theorem aggregate_consumes {level : Nat} {args : List Term} {k : Key}
    (h : k ∈ unconsumed level args) : k.1 ≠ level := by
  simpa [keyHere] using (List.mem_filter.mp h).2

private def arrayType (ts : List Term) : Check ScalarType := do
  let x :: _ := ts | outside
  need (ts.all fun y => simple y && !y.subquery && y.base == x.base && y.coll == x.coll)
  need (sortable x.base || x.base == recordTy)
  return .array x.base

private def rowShape (t : Term) := if t.base == recordTy then t.fields else [t.base]

private def equality (xs ys : List ScalarType) : Check Unit := do
  need (!xs.isEmpty && xs.length == ys.length)
  for (x,y) in xs.zip ys do
    if (integral x && y == .bool) || (x == .bool && integral y) then return ← reject "42883"
    need (eqTypes x y)

private def sublink (arg : Term) (p : Projection) : Check Term := do
  need (!arg.returnsSet)
  let targets := p.columns.map (·.type.base)
  equality (rowShape arg) targets
  return merge .bool [arg,p.use .bool]

private def textColl (a b : Term) : Check (Option CollationId) := do
  if a.explicitColl && b.explicitColl && a.coll != b.coll then return ← reject "42P21"
  if a.explicitColl then return a.coll
  if b.explicitColl then return b.coll
  if a.coll == b.coll then return a.coll
  if a.coll == some .databaseDefault then return b.coll
  if b.coll == some .databaseDefault then return a.coll
  return none

private def literal : Advanced.Expr → Check Term
  | .literal (.int i) => do
    need (i ≤ 2147483647)
    return {base := .int32,nullable := false}
  | .literal (.bool _) => return {base := .bool,nullable := false}
  | .literal (.text _) => return {base := .text,nullable := false,unknown := true}
  | .null => return {base := .text,unknown := true}
  | _ => outside

private def stockSet (path : List Name) (args : List Term) : Check ScalarType := do
  let name ← requireSome (builtinName path)
  need (args.all simple)
  let types : List ScalarType := args.map (·.base)
  match name,types with
  | "generate_series",[.int32,.int32] | "generate_series",[.int32,.int32,.int32] => return .int32
  | "unnest",[.array t] => need (sortable t); return t
  | "unnest",ts => need (ts.length > 1 && ts.length ≤ 100 && ts.all (·.isArray)); reject "42883"
  | _,_ => outside


private def cast (arg : Advanced.Expr) (x : Term) (t : Advanced.DataType) : Check Term := do
  let converted := fun ty => {merge ty [x] with nullable := x.nullable}
  need (!x.returnsSet && decide (DataTypeWellFormed t))
  match t with
  | ⟨.numeric,mods⟩ => need (integral x.base); return converted (.numeric mods)
  | ⟨.text,[]⟩ =>
    need (textual x.base || integral x.base)
    return {converted .text with coll := some (x.coll.getD .databaseDefault)}
  | ⟨.int,[]⟩ =>
    if let .literal (.text s) := arg then
      match LiteralInput.classify .int32 s with
      | .accepted => return converted .int32
      | .refused code => return ← reject code
      | _ => outside
    need (integral x.base)
    return converted .int32
  | ⟨.json,[]⟩ =>
    let .literal (.text raw) := arg | outside
    need (["[]","{}","null"].contains raw)
    return converted .json
  | ⟨.named ns "record",[]⟩ =>
    need (ns.all (· == "pg_catalog") && x.base == recordTy && !x.fields.isEmpty)
    return x
  | _ => outside

private def rowMember (xs : List Term) (field : Name) : Check Term := do
  let some (_,i) := xs.zipIdx.find? (fun (_,i) => field == "f" ++ toString (i+1)) | outside
  requireSome xs[i]?

private def call (c : Context) (path : List Name) (args : List Advanced.Expr) (ts : List Term) : Check Term := do
  if let some (.noRoutine _) := QueryLookup.callFailure path args false then
    -- A function name may denote an attribute on a single composite.
    need (ts.all (fun t => simple t && sortable t.base))
    return ← reject "42883"
  let name ← requireSome (builtinName path)
  if name == "string_agg" then
    let [x,y] := ts | outside
    need (x.base == .text && !x.unknown && y.base == .text)
    return ← aggregate c name .text ts
  let t ← stockSet path ts
  return {merge t ts with returnsSet := true}

private def compareRow (left right : List Term) (lraw : List Advanced.Expr) : Check Unit := do
  need (!left.isEmpty && left.length == right.length)
  for ((a,b),raw) in (left.zip right).zip lraw do
    if b.base == .array recordTy then
      let .literal (.text s) := raw | outside
      need (!s.isEmpty && s.toList.all Char.isDigit)
      return ← reject "22P02"
    need (compatible a b)
    if textual a.base && textual b.base then
      let _ ← textColl a b
      pure ()

private def rankName (name : List Name) :=
  (builtinName name).any fun n => ["row_number","rank","dense_rank"].contains n

private def expr (c : Context) (child : Advanced.Query → Check Projection) :
    Nat → Advanced.Expr → Check Term
  | 0,_ => outside
  | fuel+1,e => do
    let visit : Advanced.Expr → Check Term := expr c child fuel
    match e with
    | .literal _ | .null => literal e
    | .column q name none => bind c.stack q name
    | .jsonAccess .field a (.literal (.text _)) =>
      let x ← visit a
      need (x.base == .jsonb && simple x)
      return merge .jsonb [x]
    | .isNull a _ =>
      let x ← visit a
      need (!x.returnsSet)
      return {merge .bool [x] with nullable := false}
    | .unary .not a =>
      let x ← visit a
      need (x.base == .bool && !x.returnsSet)
      return merge .bool [x]
    | .binary op a b =>
      let x ← visit a
      need (!x.returnsSet)
      if op == .and || op == .or then need (x.base == .bool)
      let y ← visit b
      need (!y.returnsSet)
      if op == .add || op == .sub || op == .mod then
        need (integral x.base && integral y.base)
        let t ← requireSome (numericResult x.base y.base)
        return merge t [x,y]
      if op == .and || op == .or then need (y.base == .bool)
      else
        need ([.eq,.ne,.lt,.le,.gt,.ge].contains op && compatible x y)
        if textual x.base && textual y.base then
          let _ ← textColl x y
          pure ()
      return merge .bool [x,y]
    | .distinctFrom a b _ =>
      let x ← visit a
      let y ← visit b
      need (simple x && simple y && x.base == recordTy && y.base == recordTy)
      equality x.fields y.fields
      for (l,r) in x.fieldCollations.zip y.fieldCollations do
        if l.isSome && r.isSome && l != r then return ← reject "42P21"
      return {merge .bool [x,y] with nullable := false}
    | .concat a b =>
      let x ← visit a
      let y ← visit b
      need (!x.returnsSet && !y.returnsSet && y.base == .text &&
        (x.base == .text || (x.base == .json && !y.unknown)))
      let coll ← textColl x y
      return {merge .text [x,y] with coll, explicitColl := x.explicitColl || y.explicitColl}
    | .collate a path =>
      let x ← visit a
      let entry ← requireSome (CollationEnv.builtin.lookup path)
      need (x.base == .text && !x.returnsSet)
      return {x with coll := some entry.id, explicitColl := true, unknown := false}
    | .fieldSelect (.row values) "row_to_json" =>
      let t ← visit (.row values)
      return merge .json [t]
    | .cast (.fieldSelect (.row values) field) target =>
      -- A field of a raw ROW containing an untyped string or NULL is
      -- an unknown-typed FieldSelect, not an unknown Const. PG16 fails
      -- to find a conversion function when the target requires one.
      need (target.modifiers.isEmpty && (target.name matches .int | .bool | .numeric | .json))
      let args ← values.mapM visit
      need (args.length ≤ 1600 && args.all simple)
      let val ← rowMember args field
      need val.unknown
      reject "XX000"
    | .cast a ty =>
      if let .named ns name := ty.name then need (ns.all (· == "pg_catalog") && name == "record")
      need (decide (DataTypeWellFormed ty))
      cast a (← visit a) ty
    | .array values =>
      let ts ← values.mapM visit
      return {merge (← arrayType ts) ts with nullable := false}
    | .row values =>
      let ts ← values.mapM visit
      need (ts.length ≤ 1600 && ts.all (fun x => simple x && sortable x.base))
      let collations := ts.map fun t => if t.explicitColl then t.coll else none
      return {merge recordTy ts with nullable := false, fields := ts.map (·.base), fieldCollations := collations}
    | .inList (.row left) values =>
      need (!values.isEmpty)
      let lhs ← left.mapM visit
      let rhs ← values.mapM fun x => do
        let .row xs := x | outside
        xs.mapM visit
      let all := lhs ++ rhs.flatten
      need (all.all simple)
      -- Record-array input conversion precedes collation resolution.
      -- Do not diagnose a colliding pair before a later failed input.
      need (!all.any (·.explicitColl) || !all.any (·.base == .array recordTy))
      for row in rhs do compareRow lhs row left
      return merge .bool all
    | .inList a values =>
      let x ← visit a
      let ys ← values.mapM visit
      need (!ys.isEmpty && (x :: ys).all simple && ys.all (compatible x) &&
        (ys.all (fun y => y.base == .int32) || ys.all (·.unknown)))
      return merge .bool (x :: ys)
    | .countAll => aggregate c "count" .int64 []
    | .aggregate fn a false =>
      let x ← visit a
      need (!x.unknown)
      aggregate c (aggregateLabel fn) (← aggregateResult fn x.base) [x]
    | .filteredAggregate .countAll predicate =>
      let p ← visit predicate
      need (simple p && p.base == .bool && !p.subquery)
      aggregate c "count" .int64 [p]
    | .filteredAggregate (.aggregate fn arg false) predicate =>
      let x ← visit arg
      need (!x.unknown)
      let p ← visit predicate
      need (simple p && p.base == .bool && !p.subquery)
      aggregate c (aggregateLabel fn) (← aggregateResult fn x.base) [x,p]
    | .pgScalar (.groupingValue n) args =>
      need (n == args.length && n > 0 && n < 32)
      let _ ← args.mapM visit
      outside
    | .pgScalar (.appliedWindow (.inline spec)) [.call path [],.pgScalar (.windowed w) []] =>
      need (rankName path && spec.inherited.isNone && spec.frame.isNone && spec.arity == 1 &&
        ["rank","row_number","dense_rank"].contains w.function.label &&
        !w.filtered && w.frame.isNone)
      reject "42P20"
    | .pgScalar (.appliedWindow (.inline spec))
        (.pgScalar (.jsonAggregate (.array .omitted orders _ none)) (arg :: keys) :: rest) =>
      need (spec.inherited.isNone && spec.arity == rest.length && !orders.isEmpty &&
        orders.length == keys.length && keys.all (· == arg) && (arg matches .column ..))
      let x ← visit arg
      need (simple x && sortable x.base)
      reject "0A000"
    | .call path args => call c path args (← args.mapM visit)
    | .exists q => return {(← child q).use .bool with nullable := false}
    | .scalarQuery q =>
      let p ← child q
      let [col] := p.columns | outside
      return {p.use col.type.base with coll := col.collation, label := some col.name}
    | .arrayQuery q =>
      let p ← child q
      let [col] := p.columns | outside
      need (sortable col.type.base)
      return {p.use (.array col.type.base) with coll := col.collation, nullable := false}
    | .quantifiedQuery .eq _ a q | .inQuery a q => sublink (← visit a) (← child q)
    | _ => outside


private def distinct (rows : Rows) := (rows.map Prod.fst).eraseDups.length == rows.length

private structure Source where
  rows : Rows
  remote : List Key := []
  whole : List Name := []
  domains : Bool := false
  heap : Bool := false

private def catalog : List SystemRelations.Descriptor :=
  (PgCatalogContract.relations.map fun r => ⟨r.name,r.kind,r.fields⟩) ++ SystemRelations.descriptors

private def column (n : Name) (ty : ScalarType) := OutputColumn.mk n ⟨ty,true⟩ ty.defaultCollation

private def descriptor (name : Name) (f : SystemRelations.Descriptor) (domains : Bool) : Source :=
  let cols := f.fields.map fun x => OutputColumn.mk x.name ⟨x.base,x.nullable⟩ x.collation
  {rows := [(name,cols)],domains, heap := f.kind == "r"}

private def table (env : Rows) (n : Name) (alias schema : Option Name) : Check Source := do
  let name := alias.getD n
  need (TableNamespace.idOK n && TableNamespace.idOK name)
  if schema == some "information_schema" then
    let r ← requireSome (SystemRelations.informationViews.find? (·.name == n))
    return descriptor name r true
  if schema.isNone then
    if let some (_,cols) := env.find? (·.1 == n) then return {rows := [(name,cols)]}
  need (schema.all (fun s => s == "pg_catalog" || s == "public"))
  if schema == some "public" || !relationNames.contains n then return ← reject "42P01"
  let r ← requireSome (catalog.find? (·.name == n))
  return descriptor name r false

private def eventColumns : List OutputColumn :=
  [column "classid" oid, column "objid" oid, column "objsubid" .int32, column "original" .bool,
   column "normal" .bool, column "is_temporary" .bool, column "object_type" .text,
   column "schema_name" .text, column "object_name" .text, column "object_identity" .text,
   column "address_names" (.array .text), column "address_args" (.array .text)]

private def rangeCall (c : Context) (child : Advanced.Query → Check Projection)
    (e : Advanced.Expr) (alias : Option Name) (names : List Name) (ord : Bool) : Check Source := do
  let .call path args := e | outside
  let ts ← args.mapM (expr c child 64)
  need (ts.all simple && alias.all TableNamespace.idOK && names.all TableNamespace.idOK)
  if let some (.noRoutine _) := QueryLookup.callFailure path args false then
    need (ts.all (fun t => sortable t.base))
    return ← reject "42883"
  let name ← requireSome (builtinName path)
  let rangeName := alias.getD name
  let whole := name == "pg_xact_commit_timestamp_origin" || name == "pg_event_trigger_dropped_objects"
  let cols ← match name,args with
    | "pg_xact_commit_timestamp_origin",[.null] =>
      pure [column "timestamp" (.timestampTZ []),column "roident" oid]
    | "pg_event_trigger_dropped_objects",[] => pure eventColumns
    | _,_ => do
      -- Multi-array UNNEST is special syntax in FROM only.
      need (name != "unnest" || args.length == 1)
      let t ← stockSet path ts
      pure [column rangeName t]
  let cols := if ord then cols ++ [column "ordinality" .int64] else cols
  need (names.length ≤ cols.length)
  return {rows := [(rangeName,renameOutput names cols)],remote := ts.flatMap (·.free),
          whole := if whole then [rangeName] else []}

/-- During FROM transformation a range function sees all preceding items.
On the right of a FULL/RIGHT join it may see the left alias but a reference
to that alias is not legal. Non-lateral derived tables skip their siblings. -/
private def ranges (env : Rows) (level : Nat) (parents : List Frame)
    (child : Frame → Advanced.Query → Check Projection) :
    Nat → Rows → List Name → Advanced.From → Check Source
  | 0,_,_,_ => outside
  | _+1,_,_,.table n a [] ns => table env n a ns
  | _+1,prior,blocked,.derived q a names lateral => do
    need (TableNamespace.idOK a && names.all TableNamespace.idOK)
    let rows := if lateral then prior else []
    let p ← child {level,rows,blocked,fromClause := true} q
    if p.aggregates.contains level then return ← reject "42803"
    need (p.aggregates.isEmpty && names.length ≤ p.columns.length && !p.columns.isEmpty)
    return {rows := [(a,renameOutput names p.columns)],remote := p.remote}
  | _+1,prior,blocked,.rangeFunction e alias names _ ord => do
    let f : Frame := {level,rows := prior,blocked,fromClause := true}
    rangeCall ⟨f,parents⟩ (child f) e alias names ord
  | _+1,prior,blocked,.functionTable spec calls => do
    need (spec.rowsFrom && spec.outerDescriptor.isEmpty && spec.descriptors.length == calls.length &&
      spec.descriptors.all List.isEmpty && !calls.isEmpty && spec.alias.all TableNamespace.idOK &&
      spec.aliases.all TableNamespace.idOK)
    let f : Frame := {level,rows := prior,blocked,fromClause := true}
    if let [e] := calls then
      return ← rangeCall ⟨f,parents⟩ (child f) e spec.alias spec.aliases spec.ordinality
    let members ← calls.mapM fun e => rangeCall ⟨f,parents⟩ (child f) e none [] false
    let cols := members.flatMap fun s => s.rows.flatMap Prod.snd
    let cols := if spec.ordinality then cols ++ [column "ordinality" .int64] else cols
    need (cols.length ≤ 1600 && spec.aliases.length ≤ cols.length)
    let alias ← requireSome spec.alias
    return {rows := [(alias,renameOutput spec.aliases cols)],remote := members.flatMap (·.remote)}
  | fuel+1,prior,blocked,.join k l r cond => do
    let left ← ranges env level parents child fuel prior blocked l
    let block := if k == .right || k == .full then left.rows.map Prod.fst ++ blocked else blocked
    let right ← ranges env level parents child fuel (prior ++ left.rows) block r
    let rows := left.rows ++ right.rows
    unless distinct rows do return ← reject "42712"
    let onKeys ← match cond with
      | .none | .comma => do need (k == .cross); pure []
      | .on e => do
        need (k == .inner)
        let f : Frame := {level,rows}
        let x ← expr ⟨f,parents⟩ (child f) 64 e
        need (simple x && !x.subquery && x.base == .bool)
        pure x.free
      | _ => outside
    return {rows, remote := left.remote ++ right.remote ++ onKeys, whole := left.whole ++ right.whole,
            domains := left.domains || right.domains, heap := left.heap || right.heap}
  | _,_,_,_ => outside

private structure Target where
  expr : Advanced.Expr
  column : OutputColumn
  term : Term

private def project (source : Source) (c : Context) (child : Advanced.Query → Check Projection)
    (item : Advanced.SelectItem) : Check (List Target) := do
  match item with
  | .expression e alias =>
    need (alias.all TableNamespace.idOK)
    if let .column none name none := e then
      if source.whole.contains name && !containsColumn c.here.rows name then
        let some (_,cs) := source.rows.find? (·.1 == name) | outside
        let keys := cs.map fun col => (c.here.level,name,col.name)
        let v : Term := {base := recordTy,free := keys,direct := keys}
        return [⟨e,column (alias.getD name) recordTy,v⟩]
    let v ← expr c child 96 e
    -- SQL identifiers in information_schema are domains. Their exact
    -- identities are irrelevant only for computed boolean outputs.
    need (!source.domains || (v.base == .bool && (e matches .isNull ..)))
    need (!v.returnsSet || (e matches .call ..))
    let name := alias.getD (v.label.getD (outputName e none))
    return [⟨e,⟨name,⟨v.base,v.nullable⟩,v.coll⟩,v⟩]
  | .all q none =>
    need (!source.domains)
    let rows := source.rows.filter (fun (name,_) => q.all (· == name))
    need (!rows.isEmpty)
    return rows.flatMap fun (r,cols) => cols.map fun x =>
      let key := (c.here.level,r,x.name)
      let v : Term := {base := x.type.base,nullable := x.type.nullable,coll := x.collation,
                       free := [key],direct := [key]}
      Target.mk (.column (some r) x.name) x v
  | _ => outside

/-- SQL92 rules compare transformed targets. Two occurrences of exactly
the same expression are allowed. A bare output name which denotes two
distinct expressions is ambiguous. Leave uncertain equivalence open. -/
private def disjoint (a b : Target) : Bool :=
  match a.expr,b.expr with
  | .literal x,.literal y => x != y
  | .column ..,.column .. => a.term.direct != b.term.direct
  | .call p xs,.call q ys =>
    builtinName p == some "generate_series" && builtinName q == builtinName p &&
      (xs ++ ys).all (· matches .literal (.int _)) && xs != ys
  | _,_ => false

private def byLabel (items : List Target) (name : Name) : Check (Option Target) := do
  let first :: rest := items.filter (·.column.name == name) | return none
  for item in rest do
    if item.expr != first.expr then
      if disjoint first item then return ← reject "42702"
      need ((item.expr matches .column ..) && (first.expr matches .column ..) &&
        item.term.direct == first.term.direct)
  return some first

private def position (items : List Target) (n : Nat) : Check Target := do
  need (n ≤ 2147483647)
  if n == 0 then return ← reject "42P10"
  let some term := items[n-1]? | reject "42P10"
  return term

private def reference (c : Context) (items : List Target) (grouping : Bool) (e : Advanced.Expr) :
    Check (Advanced.Expr × Term) := do
  if let .literal (.int n) := e then
    let t ← position items n
    return (t.expr,t.term)
  if let .column none name none := e then
    if !grouping || !containsColumn c.here.rows name then
      if let some t ← byLabel items name then return (t.expr,t.term)
  need (e matches .column .. | .concat (.column ..) (.literal (.text _)))
  return (e,← expr c (fun _ => outside) 16 e)

private def groupingKeys (groupBy : List Advanced.Expr) : Check (List Advanced.Expr) := do
  let groups ← groupBy.mapM fun e => do
    match e with
    | .pgScalar (.grouping kind n) xs =>
      need ((kind == .rollup || kind == .cube) && !xs.isEmpty && xs.length == n && n ≤ 8)
      pure xs
    | _ => pure [e]
  need (groups.length ≤ 8 && groups.flatten.length ≤ 8)
  return groups.flatten

private def orderTerm (c : Context) (items : List Target) (order : Advanced.OrderBy) : Check Term := do
  need (order.direction matches .basic _)
  let (_,x) ← reference c items false order.expr
  need (sortable x.base && (!textual x.base || x.coll.isSome))
  return x

private def groupKey (c : Context) (items : List Target) (e : Advanced.Expr) :
    Check (List Key × Bool) := do
  let (resolved,x) ← reference c items true e
  if x.aggregates.contains c.here.level then return ← reject "42803"
  need (!x.returnsSet && !x.subquery && x.aggregates.isEmpty)
  if x.base == .json then return ← reject "42883"
  need (sortable x.base && (!textual x.base || x.coll.isSome))
  match resolved with
  | .column .. => return (x.free,false)
  | .literal .. => return ([],false)
  | .concat (.column ..) (.literal (.text _)) => return ([],true)
  | _ => outside

private def page (c : Context) (e : Advanced.Expr) : Check (List Key) := do
  let t ← expr c (fun _ => outside) 32 e
  need (simple t && integral t.base)
  if t.free.any (keyHere c.here.level) then return ← reject "42P10"
  return t.free


private def grouped (level : Nat) (keys : List Key) (terms : List Term) :=
  terms.all fun t => t.free.all fun k => !keyHere level k || keys.contains k

private theorem grouped_local {level : Nat} {keys : List Key} {terms : List Term}
    (h : grouped level keys terms = true) {v : Term} (hv : v ∈ terms) {k : Key}
    (hk : k ∈ v.free) (here : k.1 = level) : k ∈ keys := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ hv) _ hk
  simpa [keyHere,here] using ok

private def projectSelect (level : Nat) (parents : List Frame) (src : Source)
    (child : Frame → Advanced.Query → Check Projection) (s : Advanced.Select) (q : Advanced.Query) :
    Check Projection := do
  let frame : Frame := {level,rows := src.rows}
  let c : Context := ⟨frame,parents⟩
  let items := (← s.items.mapM (project src c (child frame))).flatten
  need (items.length + q.orderBy.length + s.groupBy.length ≤ 1664)
  let predicate ← s.whereClause.mapM (expr c (child frame) 96)
  need (predicate.all (fun p => simple p && p.base == .bool) && s.having.isNone)
  let sorts ← q.orderBy.mapM (orderTerm c items)
  let groups ← (← groupingKeys s.groupBy).mapM (groupKey c items)
  if s.distinct || !s.distinctOn.isEmpty then
    need (sorts.isEmpty && groups.isEmpty && items.all (fun t => simple t.term))
    if s.distinctOn.isEmpty then need (items.all fun t => sortable t.term.base)
    else
      for e in s.distinctOn do
        let (_,x) ← reference c items false e
        need (simple x && sortable x.base && !x.subquery)
  let offsets ← q.offset.mapM (page c)
  let limits ← q.limit.mapM (page c)
  need (q.locking.isEmpty)
  let terms := items.map (·.term) ++ sorts
  let all := terms ++ predicate.toList
  let aggs := all.flatMap (·.aggregates)
  if aggs.contains level || !groups.isEmpty then
    need (!terms.any (·.returnsSet))
    if groups.any Prod.snd then
      -- Non-variable grouping terms do not expose their operands.
      need (sorts.isEmpty && items.all (fun t => t.term.free.isEmpty || (t.expr matches .column ..)))
    let refs := groups.flatMap Prod.fst
    unless grouped level refs terms do
      -- A base relation could have a functional dependency on a primary
      -- key. A derived row or table function has no such exemption.
      need (groups.isEmpty || !src.heap)
      return ← reject "42803"
  let refs := src.remote ++ all.flatMap (·.free) ++ groups.flatMap Prod.fst ++
    offsets.getD [] ++ limits.getD []
  return {columns := items.map (·.column), remote := refs.filter (!keyHere level ·),
          aggregates := aggs.filter (· != level), hasAggregates := aggs.contains level}

private def values (rows : List (List Advanced.Expr)) : Check Projection := do
  let first :: rest := rows | outside
  need (!first.isEmpty && first.length ≤ 1664)
  let ts ← first.mapM literal
  for r in rest do
    let us ← r.mapM literal
    need (ts.length == us.length && (ts.zip us).all (fun (t,u) => t.base == u.base))
  let cols := ts.zipIdx.map fun (t,i) =>
    OutputColumn.mk ("column" ++ toString (i+1)) ⟨t.base,t.nullable || !rest.isEmpty⟩ t.coll
  return {columns := cols}

private def closed (p : Projection) := p.remote.isEmpty && p.aggregates.isEmpty

/-- A direct recursive UNION ALL checks the anchor before making its
descriptor visible to the step. The step must preserve each type and
collation. A GROUP BY without a recursive aggregate is allowed. -/
private def definition (visit : Rows → Advanced.Query → Check Projection)
    (env : Rows) (recursive : Bool) (x : Advanced.CTE) : Check Rows := do
  need (x.options == {} && TableNamespace.idOK x.name && x.columns.all TableNamespace.idOK &&
    !env.any (·.1 == x.name) && !relationNames.contains x.name)
  if !recursive then
    let p ← visit env x.query
    need (closed p && x.columns.length ≤ p.columns.length)
    return (x.name,renameOutput x.columns p.columns) :: env
  let ⟨.set .union true anchor step,[],false,[],none,none,[],false⟩ := x.query | outside
  let .select left := anchor.body | outside
  let .select right := step.body | outside
  let some (.table n _ [] none) := right.source | outside
  need (n == x.name && left.source.isNone && anchor.ctes.isEmpty && step.ctes.isEmpty &&
    (recursiveReferences x.name false true anchor).count == 0 &&
    recursiveReferences x.name false true step == ⟨1,true⟩)
  let a ← visit env anchor
  need (closed a && !a.hasAggregates && x.columns.length ≤ a.columns.length &&
    !a.columns.isEmpty && a.columns.all (fun col => integral col.type.base || col.type.base == .bool))
  let cols := renameOutput x.columns (a.columns.map nullableColumn)
  let next := (x.name,cols) :: env
  let b ← visit next step
  need (closed b && !b.hasAggregates && a.columns.length == b.columns.length &&
    (cols.zip b.columns).all (fun (l,r) => l.type.base == r.type.base && l.collation == r.collation))
  return next

private def query : Nat → Rows → List Frame → Advanced.Query → Check Projection
  | 0,_,_,_ => outside
  | fuel+1,env,parents,q => do
    if let .values rows := q.body then
      need (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.limit.isNone && q.offset.isNone &&
        q.orderBy.isEmpty)
      return ← values rows
    let .select s := q.body | outside
    need ((!q.recursive || q.ctes.length == 1) && (q.ctes.isEmpty || parents.isEmpty))
    let mut bindings := env
    for x in q.ctes do
      bindings ← definition (fun rs => query fuel rs []) bindings q.recursive x
    let level := parents.length
    let nested := fun frame => query fuel bindings (frame :: parents)
    let src ← match s.source with
      | some f => ranges bindings level parents nested 64 [] [] f
      | none => pure {rows := []}
    projectSelect level parents src nested s q

abbrev Decision := Except String (List OutputColumn)

def evaluate (q : Advanced.Query) : Option Decision :=
  match query 16 [] [] q with
  | .ok p => if closed p then some (.ok p.columns) else none
  | .error (some code) => some (.error code)
  | .error none => none

/-- Successful projection certificates discharge all lexical references
and aggregate owners, including those entering through nested SELECTs. -/
private theorem projection_closed {q : Advanced.Query} {cols : List OutputColumn}
    (h : evaluate q = some (.ok cols)) :
    ∃ r : Projection, query 16 [] [] q = .ok r ∧ r.columns = cols ∧
      r.remote = [] ∧ r.aggregates = [] := by
  unfold evaluate at h
  cases hc : query 16 [] [] q with
  | error e => cases e <;> simp [hc] at h
  | ok r =>
    by_cases hc' : closed r
    · have both : r.remote = [] ∧ r.aggregates = [] := by simpa [closed] using hc'
      exact ⟨r, rfl, by simpa [hc,hc'] using h, both⟩
    · simp [hc,hc'] at h

def check? (q : Advanced.Query) : Option {result // evaluate q = some result} :=
  match evaluate q with
  | none => none
  | some result => some ⟨result,rfl⟩

def failureDetail : String → String
  | "42P01" => "A relation or range name is absent in this scope"
  | "42703" => "A referenced column is absent in this scope"
  | "42702" => "The reference identifies more than one column or target"
  | "42712" => "A relation alias is already in use"
  | "42803" => "An aggregate or an ungrouped column is not legal at this query level"
  | "42P10" => "A reference is not legal in this clause"
  | "42P20" => "Window functions are not legal inside window definitions"
  | "0A000" => "Aggregate ORDER BY is not implemented for a window function"
  | "42P21" => "Explicit collations disagree"
  | "XX000" => "PostgreSQL cannot find a conversion function for an unknown record field"
  | "22P02" => "An input constant is malformed for its required type"
  | _ => "A required stock function, operator or grouping identity is missing"

end SQLean.InitialCatalog.QueryScopes

