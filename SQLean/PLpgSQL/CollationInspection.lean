import SQLean.InitialCatalog.Query
import SQLean.PLpgSQL.SessionCommand

/-! A descriptor inspection first prepares a query, then installs it as
a temporary view. The view supplies the identity for the pg_attribute
scan. Its columns, including noncollatable columns, survive both LEFT
JOINs. The exception handler can free a plan even after subtransaction
rollback has discarded the view. -/
namespace SQLean.PLpgSQL.CollationInspection
open Advanced SelectContract

structure Frame where
  queryArg : Name
  pathArg : Name
  phase : Name
  state : Name
  output : Name
  prepareHead : String
  createHead : String
  planName : Name
  viewName : Name
  attributes : Name
  collations : Name
  namespaces : Name

private def str (s : String) := Advanced.Expr.literal (.text s)
private def localRef (n : Name) := Advanced.Expr.column none n none
private def field (a n : Name) := Advanced.Expr.column (some a) n none
private def eq (l r : Advanced.Expr) := Advanced.Expr.binary .eq l r
private def obj (fields : List Advanced.Expr) := Advanced.Expr.call ["jsonb_build_object"] fields

private def metadata (f : Frame) : Advanced.Query :=
  let a := field f.attributes
  let c := field f.collations
  let n := field f.namespaces
  let typ := Advanced.Expr.call ["format_type"] [a "atttypid",a "atttypmod"]
  let enc := Advanced.Expr.caseExpr none
    [(eq (c "collencoding") (.unary .neg (.literal (.int 1))),.null)]
    (some (.call ["pg_encoding_to_char"] [c "collencoding"]))
  let coll := Advanced.Expr.caseExpr none [(eq (a "attcollation") (.literal (.int 0)),.null)]
    (some (obj [str "schema",n "nspname",str "name",c "collname",str "encoding",enc]))
  let item := obj [str "name",a "attname",str "type",typ,str "collation",coll]
  let agg := Advanced.Expr.pgScalar (.orderedCall ["jsonb_agg"] [none] [{}]) [item,a "attnum"]
  let left := Advanced.From.join .left (.table "pg_attribute" (some f.attributes) [] none)
    (.table "pg_collation" (some f.collations) [] none) (.on (eq (c "oid") (a "attcollation")))
  let joined := Advanced.From.join .left left (.table "pg_namespace" (some f.namespaces) [] none)
    (.on (eq (n "oid") (c "collnamespace")))
  let rel := Advanced.Expr.cast (str ("pg_temp." ++ f.viewName)) ⟨.named none "regclass",[]⟩
  {body := .select {
    items := [.expression agg none], source := some joined,
    whereClause := some (.binary .and (eq (a "attrelid") rel) (.binary .gt (a "attnum") (.literal (.int 0))))}}

private def release (f : Frame) (rest : PLProgram) :=
  PLProgram.sqlStatement (.deallocate (some f.planName)) rest

private def result (prepared viewed columns : Advanced.Expr) :=
  PLProgram.returnValue (obj [str "prepare",prepared,str "view",viewed,str "columns",columns]) .done

private def handler (f : Frame) : PLProgram :=
  let present : Advanced.Query := {body := .select {
    items := [.expression (.literal (.int 1)) none]
    source := some (.table "pg_prepared_statements" none [] none)
    whereClause := some (eq (localRef "name") (str f.planName))}}
  let state := fun label fallback => Advanced.Expr.caseExpr none
    [(eq (localRef f.phase) (str label),localRef f.state)] (some fallback)
  .diagnostics true [(f.state,.sqlstate)] (.branch (.exists present) (release f .done) .done
    (result (state "prepare" (str "00000")) (state "view" .null) .null))

private def program (f : Frame) : PLProgram :=
  let finish := result (str "00000") (str "00000") (localRef f.output)
  let drop := PLProgram.sqlStatement (.dropView (some "pg_temp") f.viewName false false) (release f finish)
  let inspect := PLProgram.intoRows (metadata f) false [f.output] drop
  let run := fun head => PLProgram.executeSQL (.runtime (.concat (str head) (localRef f.queryArg))) [] .discard
  let setting := Advanced.Expr.call ["set_config"] [str "search_path",localRef f.pathArg,.literal (.bool true)]
  let commands := PLProgram.perform setting
    (run f.prepareHead (.assign f.phase (str "view") (run f.createHead inspect)))
  .handled [.scalar ⟨f.phase,⟨.text,[]⟩,false,false,some (str "prepare")⟩,
            .scalar ⟨f.state,⟨.text,[]⟩,false,false,none⟩,
            .scalar ⟨f.output,⟨.jsonb,[]⟩,false,false,none⟩]
    commands (.last [.others] (handler f)) .done

private def namesOK (f : Frame) : Bool :=
  let vars := [f.queryArg,f.pathArg,f.phase,f.state,f.output]
  let aliases := [f.attributes,f.collations,f.namespaces]
  (vars ++ aliases ++ [f.planName,f.viewName]).all RuntimeSQL.simpleIdentifier &&
    (vars ++ aliases).eraseDups.length == vars.length + aliases.length &&
    vars.all (fun n => !["found","sqlstate","sqlerrm","name"].contains n)

private def decodeFrame (r : Routine) : Option Frame := do
  guard (!r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty && r.properties.isEmpty &&
    r.writtenTypes.isEmpty && r.result == .scalar ⟨.jsonb,[]⟩)
  let [⟨some arg,⟨.text,[]⟩,.input⟩,⟨some path,⟨.text,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql b := r.body | none
  let .handled [.scalar phase,.scalar state,.scalar cols] (.perform _ first) _ _ := b | none
  let .executeSQL (.runtime (.concat (.literal (.text prep)) _)) _ _ (.assign _ _ second) := first | none
  let .executeSQL (.runtime (.concat (.literal (.text create)) _)) _ _ (.intoRows q _ _ tail) := second | none
  let .select s := q.body | none
  let some (.join _ (.join _ (.table _ (some a) ..) (.table _ (some c) ..) _)
    (.table _ (some n) ..) _) := s.source | none
  let .sqlStatement (.dropView _ view ..) (.sqlStatement (.deallocate (some plan)) _) := tail | none
  let f : Frame := ⟨arg,path,phase.name,state.name,cols.name,prep,create,plan,view,a,c,n⟩
  guard (namesOK f && b == program f)
  return f

private def single (sql : String) : Option Advanced.Statement := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains (Char.ofNat 0))
  let raw ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
  (Advanced.parse sql).toOption

private def prepare (f : Frame) (q : Advanced.Query) : PreparedQuery := ⟨f.planName,[],.query q,[]⟩

private def view (f : Frame) (q : Advanced.Query) : ViewDefinition :=
  ⟨none,f.viewName,[],q,false,false,.temporary,[],none,none⟩

private def bind (f : Frame) (sql : String) : Option Advanced.Query := do
  let .query q ← single sql | none
  guard ((← single (f.prepareHead ++ sql)) == .prepared (.prepare (prepare f q)) &&
    (← single (f.createHead ++ sql)) == .view (.define (view f q)))
  return q

private def emptyNS := ViewDefinitionContract.defaultNamespace [] [] "pg_temp"

structure Static (r : Routine) where
  frame : Frame
  recognized : decodeFrame r = some frame
  preparePrefix : frame.prepareHead.toLower = "prepare " ++ frame.planName ++ " as "
  viewPrefix : frame.createHead.toLower = "create temp view " ++ frame.viewName ++ " as "

def derive? (r : Routine) : Option (Static r) := do
  match recognized : decodeFrame r with
  | none => none
  | some f =>
    if a : f.prepareHead.toLower = "prepare " ++ f.planName ++ " as " then
      if b : f.createHead.toLower = "create temp view " ++ f.viewName ++ " as " then
        return ⟨f,recognized,a,b⟩
    none

private def command? (source : String) : Option String := do
  let someInput ← SessionCommand.inputs? source
  let .types path := someInput.extra | none
  guard (["pg_catalog","pg_catalog, public","public, pg_catalog"].contains path)
  return someInput.sql

structure Certificate (p : Profile) (r : Routine) (source : String) where
  shape : Static r
  command : String
  supplied : command? source = some command
  query : Advanced.Query
  expansion : bind shape.frame command = some query
  created : ViewDefinitionContract.Certificate p [] emptyNS {} (view shape.frame query)
  prepared : SessionCommand.Cycle p (prepare shape.frame query) false created.output
  address : created.id = ("pg_temp",shape.frame.viewName)
  fresh : created.replaced = false

def check? (p : Profile) (r : Routine) (source : String) (fuel : Nat) :
    Option (Certificate p r source) := do
  let shape ← derive? r
  match supplied : command? source with
  | none => none
  | some sql =>
    match expansion : bind shape.frame sql with
    | none => none
    | some q =>
      let prep ← (PreparedContract.checkDefinition p [] (prepare shape.frame q) fuel).toOption
      let created ← (ViewDefinitionContract.check p [] emptyNS {} (view shape.frame q) fuel).toOption
      if same : prep.val = created.output then
        if address : created.id = ("pg_temp",shape.frame.viewName) then
          if fresh : created.replaced = false then
            let cycle := SessionCommand.cycle prep.property (q := q) (executes := false) rfl (by simp)
            return ⟨shape,sql,supplied,q,expansion,created,same ▸ cycle,address,fresh⟩
      none

/-- The aggregate ranges over the user attributes, in increasing
attnum order. For stock collations a unique collation and namespace
row is visible. The LEFT JOINs retain attributes without a collation. -/
structure Attribute where
  number : Nat
  name : Name
  type : ScalarType
  collation : Option CollationId
  deriving Repr, DecidableEq

def attributes (cols : List OutputColumn) : List Attribute :=
  cols.zipIdx.map fun (c,i) => ⟨i+1,c.name,c.type.base,c.collation⟩

theorem attributeCount (cols : List OutputColumn) :
    (attributes cols).length = cols.length := by simp [attributes]

theorem attributeAt (cols : List OutputColumn) (i : Nat) (h : i < cols.length) :
    (attributes cols)[i]'(by rwa [attributeCount]) =
      ⟨i+1,cols[i].name,cols[i].type.base,cols[i].collation⟩ := by
  simp [attributes,List.getElem_zipIdx]

def Certificate.fields (c : Certificate p r source) : List Attribute :=
  attributes c.created.output

theorem Certificate.preparedWidth (c : Certificate p r source) :
    c.fields.length = c.created.output.length := attributeCount _

private def catalogConditions := ["The two non-null text arguments specify the complete SQL query and a stock search path. The initial prepared registry, temporary namespace and public schema are empty.",
  "Stock pg_attribute, pg_collation and pg_namespace with unique OIDs and unshadowed JSONB, formatting, encoding and session functions. The caller may create temporary views. No concurrent DDL or hooks."]

def caughtConditions := catalogConditions ++ [
  "The exception block handles the indicated static error. The prepared entry is absent after failed preparation or explicitly deallocated after failed view creation. The handler and cleanup must execute without further errors."]

def conditions := catalogConditions ++ [
  "The contract covers preparation and the normal descriptor inspection path. Metadata values, planner errors and runtime exceptions are external."]

def report? (stmt : Advanced.Statement) : Option Lean.Json := do
  let .routine r := stmt | none
  let proof ← derive? r
  return Lean.Json.mkObj [("kind","dynamic"), ("stage","temporary-view-description"),
    ("conditions",Lean.toJson conditions), ("preparedName",Lean.toJson proof.frame.planName),
    ("temporaryViewName",Lean.toJson proof.frame.viewName),
    ("obligations",Lean.toJson ["Supply both arguments and verify the two command expansions.",
      "Prove that preparing and registering the view yield the same descriptor."])]


/-- Recoverable command errors follow the handler in the verified program.
Before preparation there is no entry in pg_prepared_statements. If creating
the view fails, the prepared entry survives and the handler deallocates it. -/
inductive Phase where
  | prepare
  | view
  deriving DecidableEq

def Phase.codes : Phase → String × Option String
  | .prepare => ("42P01", none)
  | .view => ("00000", some "42701")

private def missingRange (q : Advanced.Query) : Option Name := do
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items,source := s.source}})
  let some (.table n _ [] ns) := s.source | none
  let some (.noRelation name) := InitialCatalog.QueryLookup.relation ns n | none
  return name

private def plainInteger (q : Advanced.Query) : Bool := Id.run do
  let .select s := q.body | return false
  return q == {body := .select {items := s.items}} && s.items.length ≤ 1600 &&
    s.items.all fun
      | .expression (.literal (.int n)) (some label) =>
        n ≤ 2147483647 && DDLContract.exactName label && DDLContract.userColumn label
      | _ => false

private def names (out : List OutputColumn) :=
  (ViewContract.viewColumns [] out).map (·.name)

inductive Caught (p : Profile) (f : Frame) (q : Advanced.Query) : Phase → Prop where
  | missing (relation : missingRange q = some name) : Caught p f q .prepare
  | duplicate (plain : plainInteger q = true)
      (prepared : SessionCommand.Cycle p (prepare f q) false out)
      (conflict : ¬ (names out).Nodup) : Caught p f q .view

theorem duplicateColumns {cols : List OutputColumn} (conflict : ¬ (names cols).Nodup) :
    ¬ ViewContract.ColumnsValid [] cols :=
  fun ok => conflict ok.2.2.2

structure Handled (p : Profile) (r : Routine) (source : String) where
  shape : Static r
  command : String
  supplied : command? source = some command
  query : Advanced.Query
  expansion : bind shape.frame command = some query
  phase : Phase
  caught : Caught p shape.frame query phase

def handled? (p : Profile) (r : Routine) (source : String) (fuel : Nat) :
    Option (Handled p r source) := do
  let shape ← derive? r
  match supplied : command? source with
  | none => none
  | some sql =>
    match expansion : bind shape.frame sql with
    | none => none
    | some q =>
      match absent : missingRange q with
      | some _ => return ⟨shape,sql,supplied,q,expansion,_,.missing absent⟩
      | none =>
        if h : plainInteger q then
          let prep ← (PreparedContract.checkDefinition p [] (prepare shape.frame q) fuel).toOption
          if bad : ¬ (names prep.val).Nodup then
            let cycle := SessionCommand.cycle prep.property (q := q) (executes := false) rfl (by simp)
            return ⟨shape,sql,supplied,q,expansion,_,.duplicate h cycle bad⟩
        none

end SQLean.PLpgSQL.CollationInspection
