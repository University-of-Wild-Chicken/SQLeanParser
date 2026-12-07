import SQLean.ViewContract.Spec
namespace SQLean.MaterializationContract
open Advanced SelectContract

def profileName := "sqlean-pg16-materialization-v0.1"
abbrev Id := ViewContract.ViewName
abbrev Row := List (Option String)

structure StoredColumn where
  name : Name
  type : DataType
  nullable : Bool
  collation : Option CollationId
  deriving Repr, BEq, DecidableEq, Inhabited

structure Index where
  unique : Bool
  immediate : Bool
  valid : Bool
  btree : Bool
  hasPredicate : Bool
  attributes : List Int
  keyCount : Nat
  nullsNotDistinct : Bool
  simpleEquality : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Store where
  id : Id
  owner : Name
  readers : List Name
  columns : List StoredColumn
  rows : List Row
  definition : Option Advanced.Query
  aliases : List Name
  populated : Bool
  indexes : List Index
  deriving Repr, BEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  ownedRoles : List Name
  schemas : List Name
  usableSchemas : List Name
  createSchemas : List Name
  creationSchema : Option Name
  searchPath : List Name
  closedNames : List Name
  otherRelations : List Id
  types : List Id
  stores : List Store
  deriving Repr, BEq, Inhabited

def lookup (s : State) (id : Id) := s.stores.find? (·.id == id)
def occupied (s : State) (id : Id) := s.otherRelations.contains id || (lookup s id).isSome
def visible (s : State) (n : Name) := s.searchPath.find? fun ns => occupied s ⟨ns,n⟩
def arrayId (id : Id) : Id := {id with name := "_" ++ id.name}

def catalog (s : State) : Advanced.Catalog := s.stores.map fun r =>
  {schema := some r.id.schema, name := r.id.name, exposeUnqualified := visible s r.id.name == some r.id.schema,
   columns := r.columns.map (fun c => {name := c.name,type := c.type,nullable := some c.nullable}),
   columnCollations := r.columns.filterMap (fun c => c.collation.map (fun col => (c.name,col)))}

def legal (s : State) := Id.run do
  let ids := s.stores.map (·.id)
  let idOk := fun (id : Id) => s.schemas.contains id.schema && DDLContract.exactName id.name
  return DDLContract.exactName s.actor && s.schemas.Nodup && s.schemas.all DDLContract.exactName &&
    s.usableSchemas.all s.schemas.contains && s.createSchemas.all s.schemas.contains &&
    s.creationSchema.all s.schemas.contains && s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains &&
    s.closedNames.all DDLContract.exactName && (ids ++ s.otherRelations).Nodup && (ids ++ s.otherRelations ++ s.types).all idOk &&
    s.types.Nodup && s.stores.all (fun r => DDLContract.exactName r.owner && s.types.contains r.id &&
      s.closedNames.contains r.id.name && s.usableSchemas.contains r.id.schema &&
      r.columns.length ≤ 1600 && (r.columns.map (·.name)).Nodup && r.columns.all (fun c => DDLContract.exactName c.name) &&
      (r.populated || r.rows.isEmpty) && (r.definition.isSome || (r.populated && r.aliases.isEmpty)) &&
      r.rows.all (fun row => row.length == r.columns.length && (row.zip r.columns).all (fun (v,c) => v.isSome || c.nullable)) && r.indexes.all (fun idx => 0 < idx.keyCount &&
        idx.keyCount ≤ idx.attributes.length && idx.attributes.all (· ≤ Int.ofNat r.columns.length)))

def projected (aliases : List Name) (output : List OutputColumn) : List StoredColumn :=
  (ViewContract.viewColumns aliases output).map fun c => ⟨c.name,c.type.base.dataType,true,c.collation⟩

def usable (i : Index) := i.unique && i.immediate && i.valid && i.btree && !i.hasPredicate &&
  !i.attributes.isEmpty && i.attributes.all (· > 0)

def indexKeys (i : Index) (rows : List Row) : List Row := rows.filterMap fun row => Id.run do
  let key := (i.attributes.take i.keyCount).map (fun a => (row[a.toNat-1]?).join)
  return if i.nullsNotDistinct || key.all Option.isSome then some key else none

def equalityDomain (c : StoredColumn) := [.int,.smallInt,.bigInt,.bool].contains c.type.name ||
  ((c.type.name == .text || c.type.name == .varchar) && c.collation == some .c)

def knownIndexes (r : Store) := r.indexes.all fun i => i.valid && i.simpleEquality && !i.hasPredicate &&
  i.attributes.all (· > 0) && (!i.unique || (i.attributes.take i.keyCount).all
    (fun a => r.columns[a.toNat-1]?.any equalityDomain))

def uniqueRows (r : Store) (rows : List Row) := r.indexes.all fun i => !i.unique || (indexKeys i rows).Nodup

def clearForRead (s : State) (actor : Name) (r : Store) := r.populated &&
  (r.owner == actor || r.readers.contains actor || (actor == s.actor && s.superuser))

private def atom (ns alias : Option Name) (cols : List StoredColumn) (row : Row) : Advanced.Expr → Option (Option String)
  | .null => some none
  | .literal (.int n) => some (some (toString n))
  | .unary .neg (.literal (.int n)) => some (some (toString (-(Int.ofNat n))))
  | .literal (.text x) => some (some x)
  | .literal (.bool b) => some (some (if b then "t" else "f"))
  | .column qualifier n schema => do
    guard (qualifier.all (fun a => some a == alias) && schema.all (fun x => some x == ns))
    let i ← cols.findIdx? (·.name == n)
    row[i]?
  | .cast (.literal (.text x)) t => do
    if t.name == .text && t.modifiers.isEmpty then return some x
    guard (t.name == .varchar)
    match t.modifiers with
    | [] => return some x
    | [n] => return some (x.take n).toString
    | _ => none
  | _ => none

private def projectRow (ns alias : Option Name) (cols : List StoredColumn) (items : List Advanced.SelectItem) (row : Row) :
    Option Row := do
  let result ← items.mapM fun item => match item with
    | .all r schema => do
      guard (r.all (fun a => some a == alias) && schema.all (fun x => some x == ns))
      pure row
    | .expression e _ => List.singleton <$> atom ns alias cols row e
  return result.flatten

/-- Pin persistent source references to the schema visible at definition time. Expand
stars against that source's current attributes, as PostgreSQL does in its stored rule. -/
private def stableExpr : Advanced.Expr → Bool
  | .literal _ | .null | .decimal _ | .column .. => true
  | .binary _ l r => stableExpr l && stableExpr r
  | .unary _ e | .isNull e _ => stableExpr e
  | .cast e t => (concreteType t).isSome && stableExpr e
  | _ => false

def bindDefinition (s : State) (q : Advanced.Query) : Option Advanced.Query := do
  let q := match q.body with
    | .namedWindows core ds [] => if NamedWindow.inert ds then {q with body := .select core} else q
    | _ => q
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.all (fun x => stableExpr x.expr) &&
    q.limit.all stableExpr && q.offset.all stableExpr)
  match q.body with
  | .values rows =>
    guard (rows.all (·.all stableExpr))
    return q
  | .select core =>
    guard (core.whereClause.all stableExpr && core.groupBy.all stableExpr && core.having.all stableExpr &&
      core.distinctOn.all stableExpr)
    let (src, allItems) ← match core.source with
      | none => pure (none, [])
      | some (.table n alias [] ns) => do
        let schema ← ns <|> visible s n
        let r ← lookup s ⟨schema,n⟩
        let qualifier := alias <|> some n
        let items := r.columns.map fun c => Advanced.SelectItem.expression (.column qualifier c.name)
        pure (some (.table n alias [] (some schema)), items)
      | _ => none
    let items ← core.items.mapM fun item => match item with
      | .all .. => pure allItems
      | .expression e _ => do guard (stableExpr e); pure [item]
    return {q with body := .select {core with items := items.flatten, source := src}}
  | _ => none

def definitionFor (s : State) (mv : Bool) (q : Advanced.Query) : Option (Option Advanced.Query) :=
  if mv then some <$> bindDefinition s q else some none

/-- A row result is a bag in PostgreSQL text output representation. Physical row order is outside the contract. -/
def resultRows (s : State) (actor : Name) (q : Advanced.Query) : Option (List Row) := do
  guard (q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty && q.locking.isEmpty && q.limit.isNone && q.offset.isNone)
  match q.body with
  | .values rows =>
    rows.mapM (fun row => row.mapM (atom none none [] []))
  | .select core =>
    guard (core.whereClause.isNone && core.groupBy.isEmpty && core.having.isNone && !core.distinct && core.distinctOn.isEmpty)
    match core.source with
    | none => return [← projectRow none none [] core.items []]
    | some (.table n alias names (some ns)) =>
      guard (names.isEmpty && s.closedNames.contains n)
      let src ← lookup s ⟨ns,n⟩
      guard (clearForRead s actor src)
      let _ ← projectRow (some ns) (alias <|> some n) src.columns core.items (List.replicate src.columns.length none)
      src.rows.mapM (projectRow (some ns) (alias <|> some n) src.columns core.items)
    | _ => none
  | _ => none

/-- Raw literal cells are used only at their native final text representation.
VALUES common-type coercions are admitted only for text, bool and integer outputs. -/
private def cellRepresented (e : Advanced.Expr) (col : SelectContract.OutputColumn) : Bool :=
  match e with
  | .literal (.text _) | .cast .. => col.type.base == ScalarType.text
  | .literal (.bool _) => col.type.base == ScalarType.bool
  | .literal (.int _) | .unary .neg (.literal (.int _)) => [ScalarType.smallInt,.int32,.int64].contains col.type.base
  | .null => true
  | _ => false

def valuesRepresented (q : Advanced.Query) (out : List SelectContract.OutputColumn) : Bool := match q.body with
  | .values rows => out.all (fun c => [ScalarType.text,.int32,.int64,.smallInt,.bool].contains c.type.base) &&
    rows.all (fun row => (row.zip out).all (fun (e,c) => cellRepresented e c))
  | _ => true

def dataRows (s : State) (who : Name) (q : Advanced.Query) (output : List OutputColumn) (withData : Bool) : Option (List Row) :=
  if !withData then some [] else if valuesRepresented q output then
    (bindDefinition s q).bind (resultRows s who) else none

def createStore (s : State) (id : Id) (aliases : List Name) (definition : Option Advanced.Query)
    (out : List OutputColumn) (rows : List Row) (withData : Bool) : State :=
  {s with types := s.types ++ [id,arrayId id],stores := s.stores ++
    [⟨id,s.actor,[],projected aliases out,rows,definition,if definition.isSome then aliases else [],
      definition.isNone || withData,[]⟩]}

def refresh (s : State) (r : Store) (rows : List Row) (withData : Bool) : State :=
  {s with stores := s.stores.map (fun x => if x.id == r.id then {x with rows,populated := withData} else x)}

def newNameAllowed (s : State) (id : Id) := s.closedNames.contains id.name && s.createSchemas.contains id.schema &&
  id.name.utf8ByteSize ≤ 62 && !occupied s id && !s.types.contains id && !s.types.contains (arrayId id)

def target (s : State) (schema : Option Name) (name : Name) := (schema <|> s.creationSchema).map (fun ns => ViewContract.ViewName.mk ns name)
def existing (s : State) (schema : Option Name) (name : Name) := (schema <|> visible s name).bind (fun ns => lookup s ⟨ns,name⟩)

def storedColumnsOk (aliases : List Name) (out : List OutputColumn) := decide (ViewContract.ColumnsValid aliases out) &&
  (projected aliases out).all (fun c => DDLContract.userColumn c.name)

def exactStorage (out : List OutputColumn) := out.all fun c => concreteType c.type.base.dataType == some c.type.base

inductive Valid (profile : Profile) (s : State) : MaterializationDDL → State → Prop where
  | create (addr : target s ns n = some dest) (available : newNameAllowed s dest = true)
      (typed : SelectValid profile (catalog s) [] q out) (cols : storedColumnsOk aliases out = true)
      (exact : exactStorage out = true) (bound : definitionFor s mv q = some definition)
      (rows : dataRows s s.actor q out d = some bag) :
      Valid profile s (.create mv guarded ns n aliases q d) (createStore s dest aliases definition out bag d)
  | present (addr : target s ns n = some dest) (present : occupied s dest = true)
      (typed : SelectValid profile (catalog s) [] q out) :
      Valid profile s (.create mv true ns n aliases q d) s
  | refresh (closed : n ∈ s.closedNames) (found : existing s ns n = some r) (owned : s.superuser || s.actor == r.owner || s.ownedRoles.contains r.owner)
      (definition : r.definition = some q)
      (index : !concurrent || (d && r.populated && r.indexes.any usable))
      (typed : SelectValid profile (catalog s) [] q out)
      (bound : (bindDefinition s q == some q) = true) (exact : exactStorage out = true)
      (shape : projected r.aliases out = r.columns)
      (rows : dataRows s r.owner q out d = some bag)
      (consistent : !d || (knownIndexes r && uniqueRows r bag)) :
      Valid profile s (.refresh concurrent ns n d) (MaterializationContract.refresh s r bag d)

structure Certificate (profile : Profile) (state : Option State) (cmd : MaterializationDDL) where
  before : State
  supplied : state = some before
  input : legal before = true
  environment : WellFormedEnvironment (catalog before) []
  collations : CollationEnvironment profile (catalog before)
  supported : SupportedEnvironment (catalog before) []
  after : State
  transition : Valid profile before cmd after
  output : legal after = true

end SQLean.MaterializationContract
