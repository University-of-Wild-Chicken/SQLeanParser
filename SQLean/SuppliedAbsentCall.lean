import SQLean.SuppliedRelation
import SQLean.SuppliedCall
import SQLean.InitialCatalog.Query

/-! An application in a supplied SELECT can only be ruled out with
a complete routine inventory. Earlier arguments must typecheck in the
actual range scope. A unary application can also denote a conversion
or an attribute of its argument, including an aliased whole row. -/
namespace SQLean.SuppliedAbsentCall
open Advanced SelectContract
abbrev Q := Advanced.Query
abbrev E := Advanced.Expr
abbrev S := SelectContract.Scope

def profileName := "sqlean-pg16-supplied-absent-call-v0.1"
def conditions := [
  "The registry enumerates all user routines on the public search path. Stock pg_catalog precedes public.",
  "The supplied tables give the visible application row types. No other application type, conversion or parser hook supplies the written name. The stock catalog is PostgreSQL 16.15."]

structure Snapshot where
  tables : Catalog
  registry : CallContract.Registry
  env : EnvironmentEvidence .basicV37 tables []
  search : registry.searchPath = ["public"]
  complete : registry.wellFormed = true

def decode? (schema : String) : Option Snapshot := do
  let fields ← (Lean.Json.parse schema >>= Lean.Json.getObj?).toOption
  guard (fields.size == 2 && fields.contains "tables" && fields.contains "routineRegistry")
  let ts ← (Advanced.decodeCatalogJson schema).toOption
  guard (!ts.isEmpty)
  let env ← (checkEnvironment .basicV37 ts []).toOption
  let some registry ← (CallContract.decodeRegistry schema).toOption | none
  guard (registry.concrete && registry.definitions.all (·.schema == some "public"))
  if h : registry.searchPath = ["public"] ∧ registry.wellFormed = true then
    return ⟨ts,registry,env.down,h.1,h.2⟩
  none

/-- Forget a *verified empty* routine list only when doing so preserves
all supplied table descriptors. A nonempty registry cannot be forgotten. -/
def tablesOnly? (schema : String) : Option String := do
  let s ← decode? schema
  guard (s.registry.definitions.isEmpty)
  let tables ← (Lean.Json.parse schema >>= (·.getObjVal? "tables")).toOption
  let reduced := (Lean.Json.mkObj [("tables",tables)]).compress
  let ts ← (Advanced.decodeCatalogJson reduced).toOption
  guard (ts == s.tables)
  return reduced

private def only (value : Lean.Json) (keys : List String) : Bool :=
  value.getObj?.toOption.any fun obj => obj.toList.all fun entry => keys.contains entry.1

/-- Do not discard a relation-kind annotation, a different search path
or a nonempty routine inventory when using the stock definition rules. -/
def definitionInput (schema : String) : Bool := Id.run do
  let .ok doc := Lean.Json.parse schema | return false
  let .ok tables := doc.getObjVal? "tables" | return false
  unless doc == Lean.Json.mkObj [("tables",tables)] do
    let .ok registry := doc.getObjVal? "routineRegistry" | return false
    unless only registry ["searchPath","definitions"] && (tablesOnly? schema).isSome do return false
  let .ok rows := tables.getArr? | return false
  for t in rows do
    unless only t ["name","schema","exposeUnqualified","columns","primaryKey","uniqueKeys",
        "namedKeys","columnCollations"] do return false
    let .ok cols := (t.getObjVal? "columns").bind Lean.Json.getArr? | return false
    unless cols.all (only · ["name","type","nullable","modifiers","default"]) do return false
    if let .ok cs := t.getObjVal? "columnCollations" then
      let .ok entries := cs.getArr? | return false
      unless entries.all (only · ["column","collation"]) do return false
  return true

structure Site where
  name : Name
  earlier : List E
  args : List E
  sumColumn : Option E := none

private def scalar : Nat → E → Bool
  | _+1,.column .. | _+1,.literal _ | _+1,.decimal _ | _+1,.null => true
  | n+1,.binary _ a b => scalar n a && scalar n b
  | n+1,.unary _ a => scalar n a
  | n+1,.array xs => !xs.isEmpty && xs.all (scalar n)
  | _,_ => false

private def named (args : List CallArgument) : Bool := Id.run do
  let mut names := []
  for a in args do
    match a with
    | .positional _ => unless names.isEmpty do return false
    | .named n _ _ =>
      if !RoutineContract.exactIdentifier n || names.contains n then return false
      names := n :: names
  return true

/-- Follow the first non-scalar operand. A missing outer application
cannot take precedence over an unresolved argument. -/
private def focus : Nat → List E → E → Option Site
  | 0,_,_ => none
  | n+1,earlier,e => do
    match e with
    | .call path args =>
      let first := args.takeWhile (scalar 32)
      if let some inner := args[first.length]? then
        return ← focus n (earlier ++ first) inner
      let [name] := path | none
      return ⟨name,earlier,args,none⟩
    | .namedCall [name] args =>
      guard (named args && args.all (fun a => scalar 32 a.expression))
      return ⟨name,earlier,args.map CallArgument.expression,none⟩
    | .pgScalar (.quantifiedCall .star [name] [] []) [] => return ⟨name,earlier,[],none⟩
    | .pgScalar (.quantifiedCall .variadic [name] names []) args =>
      guard (names.all Option.isNone && args.all (scalar 32) &&
        args.getLast?.any (fun a => a matches .array _))
      return ⟨name,earlier,args,none⟩
    | .pgScalar (.withinGroup sorts) (.call [name] args :: keys) =>
      guard ((args ++ keys).all (scalar 32) && sorts.all (fun k => k.direction.stock))
      return ⟨name,earlier,args ++ keys,none⟩
    | .pgScalar (.appliedWindow _) (head :: _) => focus n earlier head
    | .jsonAccess _ a _ | .pgScalar (.operatorCall _ _) (a::_) => focus n earlier a
    | .pgScalar (.windowed w) (a :: offset :: _) =>
      guard (w.function == .aggregate .sum false && !w.filtered &&
          w.window.partitionBy.isEmpty && w.window.orderBy.isEmpty &&
          w.frame.any (fun f => f.legal && f.mode == .rows && f.start.offset) && scalar 32 a)
      -- Frame offsets cannot depend on the local row. Only closed
      -- literal arguments can witness a failed lookup at this point.
      let .call [name] args := offset | none
      guard (args.all (fun t => t matches .literal _))
      return ⟨name,earlier ++ [a],args,some a⟩
    | _ => none

private def targets (extended : Bool) : List E → List Advanced.SelectItem → Option Site
  | before,.expression e _ :: rest =>
    if scalar 32 e then targets extended (before ++ [e]) rest
    else if extended then
      match e with
      | .fieldSelect (.pgScalar (.recordStar [_]) []) _ => targets true (before ++ [e]) rest
      -- PostgreSQL transforms the argument before looking up the
      -- enclosing aggregate or transforming the grouping keys.
      | .aggregate _ arg _ => focus 32 before arg
      | _ => focus 32 before e
    else focus 32 before e
  | _,_ => none

inductive Stage where
  | ordinary
  | projection
  | afterStar

structure Request where
  src : Option Advanced.From
  site : Site
  rangeCall : Bool
  stage : Stage

/-- A call on literal arguments cannot depend on an out-of-scope
sibling. This restriction also excludes an unqualified field accessor. -/
private def literalCall (e : E) : Option Site := do
  let .call [name] args := e | none
  guard (args.all fun arg => arg matches .literal _)
  return ⟨name,[],args,none⟩

private def countCall (q : Q) : Option Request := do
  let ⟨.select ⟨[.all none none],some src,none,[],none,false,[]⟩,
    [],false,[],some e,none,[],false⟩ := q | none
  guard (src matches .table ..)
  return ⟨some src,← literalCall e,false,.ordinary⟩

private def rangeInput (q : Q) : Option E := do
  let ⟨.select s,[],false,_,_,_,[],_⟩ := q | none
  let some (.rangeFunction e ..) := s.source | none
  return e

private def ordinaryRequest? (q : Q) : Option Request := do
  let ⟨.select s,[],false,_,_,_,[],_⟩ := q | none
  match s.source with
  | some (.rangeFunction e ..) => return ⟨none,← focus 32 [] e,true,.ordinary⟩
  | some (.join .cross left (.rangeFunction e ..) k) =>
    guard (k == .comma || k == .none)
    return ⟨some left,← focus 32 [] e,true,.ordinary⟩
  | some (.join _ left (.rangeFunction e ..) (.on _)) =>
    guard (left matches .table ..)
    return ⟨some left,← literalCall e,true,.ordinary⟩
  | some (.join _ left (.derived child ..) _) =>
    if let some e := rangeInput child then
      guard (left matches .table ..)
      return ⟨some left,← literalCall e,true,.ordinary⟩
    return ⟨s.source,← targets false [] s.items,false,.ordinary⟩
  | src =>
    if let some site := targets false [] s.items then return ⟨src,site,false,.ordinary⟩
    countCall q

/-- With a closed, empty registry we can also follow target operands
and the WHERE expression after a successful star expansion. -/
def request? (q : Q) : Option Request := do
  if let some r := ordinaryRequest? q then return r
  let ⟨.select s,[],false,_,_,_,[],_⟩ := q | none
  let some src := s.source | none
  if let some site := targets true [] s.items then
    return ⟨some src,site,false,.projection⟩
  let [.all none none] := s.items | none
  let some (.call [name] args) := s.whereClause | none
  guard (args.all (scalar 32))
  return ⟨some src,⟨name,[],args,none⟩,false,.afterStar⟩

def systemFields : List Name := ["ctid","tableoid","xmin","xmax","cmin","cmax"]

/-- A joined range variable can be null-extended without losing its
row type. The explicit star binds a range variable even when an
unqualified reference would first bind a column of the same name. -/
private def rowFields? (s : S) (ref : Name) (star := false) : Option (List Name) := do
  guard (RoutineContract.exactIdentifier ref)
  unless star do guard (!systemFields.contains ref && !s.output.any (·.name == ref))
  let [r] := s.matchingRelations ref | none
  guard r.origin.isBase
  return r.columns.map (·.name)

private def attributes (s : S) (site : Site) : List Name :=
  match site.args with
  | [.column none ref none] =>
    match rowFields? s ref with
    | some fields => systemFields ++ fields
    | none => []
  | _ => []

/-- Every possible binding has a name in one of the lookup inventories.
For a scalar value there are no composite attributes. -/
inductive Candidate (snap : Snapshot) (scope : S) (site : Site) : Prop where
  | builtin (entry : site.name ∈ InitialCatalog.routineNames)
  | user (entry : site.name ∈ snap.registry.definitions.map (·.name))
  | conversion (entry : site.name ∈ InitialCatalog.catalogNames)
  | tableType (entry : site.name ∈ snap.tables.map (·.name))
  | field (entry : site.name ∈ attributes scope site)

def absent? (snap : Snapshot) (scope : S) (site : Site) :
    Option (PLift (¬ Candidate snap scope site)) := do
  if h : site.name ∉ InitialCatalog.routineNames ∧
      site.name ∉ snap.registry.definitions.map (·.name) ∧
      site.name ∉ InitialCatalog.catalogNames ∧ site.name ∉ snap.tables.map (·.name) ∧
      site.name ∉ attributes scope site then
    return ⟨by
      rintro (⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩ | ⟨m⟩)
      · exact h.1 m
      · exact h.2.1 m
      · exact h.2.2.1 m
      · exact h.2.2.2.1 m
      · exact h.2.2.2.2 m⟩
  none

inductive Ready (scope : S) : List E → Prop where
  | scalar (valid : ExprListValid [] scope args types [])
      (collations : ExprCollationListValid .basicV37 [] scope args types cs)
      (ordinary : args.all (SuppliedAbsentCall.scalar 32) = true) : Ready scope args
  | row (bound : rowFields? scope ref = some fields) : Ready scope [.column none ref]
  | field (bound : rowFields? scope ref true = some fields) (unique : fields.count name = 1)
      (exactName : RoutineContract.exactIdentifier name = true) :
      Ready scope [.fieldSelect (.pgScalar (.recordStar [ref]) []) name]

private def ready? (s : S) (args : List E) (empty : Bool) : Option (PLift (Ready s args)) := do
  match shape : args with
  | [.column none ref none] =>
    if empty || SuppliedRelation.whole s ref then
      match bound : rowFields? s ref with
      | some _ => return ⟨shape.symm ▸ Ready.row bound⟩
      | none => pure ()
  | [.fieldSelect (.pgScalar (.recordStar [ref]) []) name] =>
    match bound : rowFields? s ref true with
    | some fields =>
      if h : fields.count name = 1 ∧ RoutineContract.exactIdentifier name = true then
        return ⟨shape.symm ▸ Ready.field bound h.1 h.2⟩
    | none => none
  | _ => pure ()
  if ordinary : args.all (scalar 32) then
    let a ← (checkExprList 1024 [] s args).toOption
    let c ← (checkCollationList 1024 .basicV37 [] s args).toOption
    if h : a.uses = [] ∧ c.types = a.types then
      return ⟨.scalar (h.1 ▸ a.valid) (h.2 ▸ c.valid) ordinary⟩
  none

private def windowReady (s : S) (r : CallContract.Registry) : Option E → Bool
  | none => true
  | some (.column qual n ns) =>
    r.definitions.isEmpty && match (s.columns qual ns).filter (·.name == n) with
    | [c] => (c.type.base matches .int32 | .int64 | .smallInt)
    | _ => false
  | _ => false

/-- A predicate lookup follows a complete target list. In particular a
wildcard expansion uses the checked join scope before the WHERE
expression is transformed. -/
inductive StageReady (s : S) (r : CallContract.Registry) : Stage → Prop where
  | ordinary : StageReady s r .ordinary
  | projection (empty : r.definitions.isEmpty = true) : StageReady s r .projection
  | afterStar (empty : r.definitions.isEmpty = true)
      (items : ItemsValidCore NoSubqueries .basicV37 [] [] s [.all none none] output [])
      (width : 0 < output.length ∧ output.length ≤ 1664) : StageReady s r .afterStar

private def stageReady? (s : S) (r : CallContract.Registry) :
    (stage : Stage) → Option (PLift (StageReady s r stage))
  | .ordinary => some ⟨.ordinary⟩
  | .projection => do
    if h : r.definitions.isEmpty = true then return ⟨.projection h⟩
    none
  | .afterStar => do
    let a ← (checkStoredItems 1024 .basicV37 s [.all none none]).toOption
    if h : r.definitions.isEmpty = true ∧ a.uses = [] ∧ 0 < a.output.length ∧ a.output.length ≤ 1664 then
      return ⟨.afterStar h.1 (h.2.1 ▸ a.valid) h.2.2⟩
    none

structure Refutation (schema : String) (q : Q) where
  snapshot : Snapshot
  input : Request
  scope : S
  supplied : decode? schema = some snapshot
  required : request? q = some input
  source : SourceValid .basicV37 snapshot.tables [] [] input.src scope []
  stage : StageReady scope snapshot.registry input.stage
  preceding : Ready scope input.site.earlier
  arguments : Ready scope input.site.args
  window : windowReady scope snapshot.registry input.site.sumColumn = true
  missing : ¬ Candidate snapshot scope input.site

theorem Refutation.noVisibleFunction (r : Refutation schema q)
    (fn : Routine) (member : fn ∈ r.snapshot.registry.definitions) : fn.name ≠ r.input.site.name := by
  intro h
  exact r.missing (.user (List.mem_map.mpr ⟨fn,member,h⟩))

def check? (schema : String) (q : Q) : Option (Refutation schema q) := do
  let .ok _ := RenderContract.inspectQuery q | none
  match supplied : decode? schema, required : request? q with
  | some snap,some input =>
    -- A composite array type can have a truncated or collision-adjusted
    -- name. Its input conversion cannot be excluded by the table names.
    guard (RoutineContract.exactIdentifier input.site.name && !input.site.name.startsWith "_" &&
      input.site.args.length ≤ 100)
    let src ← (checkSource 1024 .basicV37 snap.tables [] [] input.src).toOption
    let stage ← stageReady? src.scope snap.registry input.stage
    if clean : src.uses = [] ∧ windowReady src.scope snap.registry input.site.sumColumn = true then
      let prior ← ready? src.scope input.site.earlier snap.registry.definitions.isEmpty
      let args ← ready? src.scope input.site.args snap.registry.definitions.isEmpty
      let miss ← absent? snap src.scope input.site
      return ⟨snap,input,src.scope,supplied,required,clean.1 ▸ src.valid,
        stage.down,prior.down,args.down,clean.2,miss.down⟩
    none
  | _,_ => none

end SQLean.SuppliedAbsentCall
