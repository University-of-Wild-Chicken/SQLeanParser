import SQLean.ViewDefinitionContract.Checker
import SQLean.ExplainContract
import SQLean.PreparedContract.Checker
import SQLean.PLpgSQL.RuntimeSQL
import Lean.Data.Json

/-! First-use contracts for query text supplied to a PREPARE wrapper.
A name is introduced in a fresh backend, optionally used, and removed.
On an exception the handler can observe the current prepared statement
inventory. No data, planner outcome or handler invocation is assumed. -/
namespace SQLean.PLpgSQL.SessionCommand
open Advanced SelectContract

inductive Extra where
  | none
  | flag (value : Bool)
  | types (declarations : String)
  deriving BEq

structure Inputs where
  sql : String
  extra : Extra

def inputs? (source : String) : Option Inputs := do
  let doc ← (Lean.Json.parse source).toOption
  let query ← (doc.getObjVal? "plpgsqlCommandText" >>= Lean.Json.getStr?).toOption
  let other := (doc.getObjVal? "plpgsqlCommandSecondArgument").toOption
  let extra ← match other with
    | none => pure Extra.none
    | some (.str s) => pure (.types s)
    | some (.bool b) => pure (.flag b)
    | _ => none
  guard (doc == Lean.Json.mkObj ([("tables",.arr #[]),("plpgsqlInitialCatalog",.bool true),
    ("plpgsqlCommandText",.str query)] ++ other.toList.map (fun v => ("plpgsqlCommandSecondArgument",v))))
  return ⟨query,extra⟩

def plain (n : Name) :=
  RuntimeSQL.simpleIdentifier n && !["found","sqlstate","sqlerrm","name"].contains n

private def ref (n : Name) := Advanced.Expr.column none n none
private def str (s : String) := Advanced.Expr.literal (.text s)

private def single (sql : String) : Option Advanced.Statement := do
  guard (sql.utf8ByteSize ≤ 4096 && !sql.contains (Char.ofNat 0))
  let raw ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
  (Advanced.parse sql).toOption

/-- The supplied text appears as the entire prepared query. Reparse both
strings so that declarations and concatenated prefixes cannot introduce
additional clauses, statements or a different query. -/
private def prepare (arg : Name) (extra : Option Name) (v : Inputs) (e : Advanced.Expr) :
    Option PreparedQuery := do
  let .concat headExpr q := e | none
  guard (q == ref arg)
  let head ← match v.extra, headExpr with
    | .types supplied, .concat (.concat (.literal (.text start)) field) (.literal (.text stop)) => do
      guard (extra.any fun n => field == ref n)
      pure (start ++ supplied ++ stop)
    | .none, .literal (.text pre) | .flag _, .literal (.text pre) => pure pre
    | _,_ => none
  let .prepared (.prepare d) ← single (head ++ v.sql) | none
  let .query query ← single v.sql | none
  guard (plain d.name && d.body == .query query)
  return d

private def release (name : Name) (next : PLProgram) :=
  PLProgram.sqlStatement (.deallocate (some name)) next

/-- The recovery path looks in pg_prepared_statements by exact name.
The name column is unambiguous because the PL parameters and locals do
not include it. If the row is absent the cleanup statement is skipped. -/
private def cleanup (n localName : Name) : PLProgram :=
  let existsPlan : Advanced.Query := {body := .select {
    items := [.expression (.literal (.int 1)) none]
    source := some (.table "pg_prepared_statements" none [] none)
    whereClause := some (.binary .eq (ref "name") (str n))}}
  .assign localName (ref "sqlstate") (.branch (.exists existsPlan) (release n .done) .done
    (.returnValue (ref localName) .done))

/-- Validate the whole exception frame against its plan name. A symbolic
header or an actual PREPARE can supply this name. -/
def guardedFrame {α : Type} (resolve : Advanced.Expr → Option α) (planName : α → Name)
    (flagged : Bool) (arg : Name) (extra : Option Name) (b : PLProgram) : Option (α × Bool) := do
  let .handled ds (.executeSQL (.runtime e) [] .discard tail) (.last [.others] handler) .done := b | none
  let d ← resolve e
  let last := release (planName d) (.returnValue (str "00000") .done)
  match ds with
  | [] => guard (handler == .returnValue (ref "sqlstate") .done)
  | [.scalar ⟨k,⟨.text,[]⟩,false,false,none⟩] =>
    guard (plain k && k != arg && some k != extra && handler == cleanup (planName d) k)
  | _ => none
  if flagged then
    let some flag := extra | none
    let .branch test (.executeSQL (.runtime (.literal (.text text))) [] .discard .done) .done after := tail | none
    guard (test == ref flag && after == last && (← single text) == .prepared (.execute (planName d) []))
    return (d,true)
  else
    guard (tail == last)
    return (d,false)

private def guarded (v : Inputs) (arg : Name) (extra : Option Name) (b : PLProgram) :
    Option (PreparedQuery × Bool) :=
  guardedFrame (prepare arg extra v) PreparedQuery.name (v.extra matches .flag _) arg extra b

private def pair (key : String) (value : Advanced.Expr) :=
  Advanced.Expr.call ["jsonb_build_object"] [str key,value]

private def stage (name key : Name) (e : Advanced.Expr) (next : PLProgram) :=
  let setValue := fun code => PLProgram.assign name (.concat (ref name) (pair key code)) .done
  PLProgram.handled [] (.executeSQL (.runtime e) [] .discard (setValue (str "00000")))
    (.last [.others] (setValue (ref "sqlstate"))) next

/-- A failed PREPARE returns before use. Success enables EXPLAIN,
EXECUTE and finally DEALLOCATE. A caught error in either middle step
updates only a JSONB field and still reaches DEALLOCATE. -/
def phaseFrame {α : Type} (resolve : Advanced.Expr → Option α) (planName : α → Name)
    (arg : Name) (b : PLProgram) : Option α := do
  let .declared ds (.handled [] (.executeSQL (.runtime e) [] .discard init)
      (.last [.others] failure) next) .done := b | none
  let d ← resolve e
  let .scalar ⟨acc,⟨.jsonb,[]⟩,false,false,start⟩ :: rest := ds | none
  guard (plain acc && acc != arg && start.all (· == str "{}"))
  match rest with
  | [] => pure ()
  | [.scalar ⟨n,⟨.text,[]⟩,false,false,none⟩] => guard (plain n && n != arg && n != acc)
  | _ => none
  guard (init == .assign acc (pair "prepare" (str "00000")) .done &&
    failure == .returnValue (.call ["jsonb_build_object"]
      [str "prepare",ref "sqlstate",str "plan",.null,str "execute",.null]) .done)
  let .handled _ _ _ (.handled _ (.executeSQL (.runtime (.literal (.text text))) ..) ..) := next | none
  guard ((← single text) == .prepared (.execute (planName d) []))
  guard (next == stage acc "plan" (.concat (str "EXPLAIN ") (ref arg))
    (stage acc "execute" (str text) (release (planName d) (.returnValue (ref acc) .done))))
  return d

private def phases (v : Inputs) (arg : Name) (b : PLProgram) : Option PreparedQuery := do
  let d ← phaseFrame (prepare arg none v) PreparedQuery.name arg b
  let .query q := d.body | none
  guard ((← single ("EXPLAIN " ++ v.sql)) == .explain [] q)
  return d

structure Plan where
  definition : PreparedQuery
  executes : Bool
  explains : Bool

def extract (r : Routine) (v : Inputs) : Option Plan := do
  guard (!r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty && r.properties.isEmpty &&
    r.writtenTypes.isEmpty)
  let ⟨some arg,⟨.text,[]⟩,.input⟩ :: more := r.arguments | none
  guard (plain arg)
  let second ← match v.extra, more with
    | .none, [] => pure none
    | .types _, [⟨some n,⟨.text,[]⟩,.input⟩]
    | .flag _, [⟨some n,⟨.bool,[]⟩,.input⟩] => do
      guard (plain n && n != arg)
      pure (some n)
    | _,_ => none
  let .plpgsql b := r.body | none
  if r.result == .scalar ⟨.text,[]⟩ then
    let (d,executes) ← guarded v arg second b
    return ⟨d,executes,false⟩
  guard (r.result == .scalar ⟨.jsonb,[]⟩ && second.isNone)
  return ⟨← phases v arg b,true,true⟩

open PreparedContract in
structure Cycle (p : Profile) (d : PreparedQuery) (executes : Bool) (out : List OutputColumn) : Prop where
  installed : Transition p [] [] (.prepare d) [] [⟨d,out⟩]
  invoked : executes = true → Transition p [] [⟨d,out⟩] (.execute d.name []) out [⟨d,out⟩]
  removed : Transition p [] [⟨d,out⟩] (.deallocate (some d.name)) [] []

open PreparedContract in
theorem cycle {d : PreparedQuery} {p : Profile} {out : List OutputColumn} {executes : Bool}
    (valid : DefinitionValid p [] d out) (query : d.body = .query q)
    (noArgs : executes = true → d.types = []) : Cycle p d executes out := by
  let entry := Entry.mk d out
  have found : named [entry] d.name = [entry] := by simp [entry,named]
  refine ⟨.prepare rfl valid, ?_, ?_⟩
  · intro h
    have kind : descriptorOnly entry.definition.body = true := by simp [entry,query,descriptorOnly]
    have args : ArgumentsValid p [] (effectiveOperands entry.definition.types []) entry.definition.types := by
      change ArgumentsValid p [] (effectiveOperands d.types []) d.types
      rw [noArgs h]
      exact .nil
    exact .execute found kind args
  · have cleaned : [entry].filter (fun e => e.definition.name != d.name) = [] := by simp [entry]
    have released := Transition.deallocate (profile := p) (catalog := []) found
    rw [cleaned] at released
    exact released

structure Certificate (p : Profile) (r : Routine) (source : String) where
  input : Inputs
  binding : inputs? source = some input
  plan : Plan
  routine : extract r input = some plan
  query : Advanced.Query
  shape : plan.definition.body = .query query
  output : List OutputColumn
  steps : Cycle p plan.definition plan.executes output
  explained : plan.explains = true → Nonempty (ExplainContract.Certificate p [] [] (.explain [] query))

def check? (p : Profile) (r : Routine) (source : String) (fuel : Nat) :
    Option (Certificate p r source) := do
  match bound : inputs? source with
  | none => none
  | some input =>
    match matched : extract r input with
    | none => none
    | some plan =>
      match body : plan.definition.body with
      | .query q =>
        let checked ← (PreparedContract.checkDefinition p [] plan.definition fuel).toOption
        if arity : plan.executes = true → plan.definition.types = [] then
          let steps := cycle checked.property body arity
          if h : plan.explains = true then
            let explained ← (ExplainContract.check p [] [] [] q fuel).toOption
            return ⟨input,bound,plan,matched,q,body,checked.val,steps,fun _ => ⟨explained⟩⟩
          else
            return ⟨input,bound,plan,matched,q,body,checked.val,steps,fun e => False.elim (h e)⟩
        none
      | _ => none

/-- Temporary views expose names, type OIDs and collations through
pg_attribute. The metadata query uses the very view just installed,
including its declared output aliases. No row values are assumed. -/
private def typeLabel := Advanced.Expr.cast
  (.cast (ref "atttypid") ⟨.named none "regtype",[]⟩) ⟨.text,[]⟩

private def displayType := Advanced.Expr.call ["format_type"] [ref "atttypid",ref "atttypmod"]

private def collation := Advanced.Expr.scalarQuery {body := .select {
  items := [.expression (ref "collname") none]
  source := some (.table "pg_collation" none [] none)
  whereClause := some (.binary .eq (ref "oid") (ref "attcollation"))}}

private def jsonAgg (item order : Advanced.Expr) :=
  Advanced.Expr.pgScalar (.orderedCall ["json_agg"] [none] [{}]) [item,order]

private def attributes := jsonAgg (.call ["json_build_object"]
  [str "name",ref "attname",str "type",displayType,str "nullable",.unary .not (ref "attnotnull"),
    str "collation",collation]) (ref "attnum")

private def metadata (name : Name) (ns : Option Name) (index : Nat)
    (items : List Advanced.SelectItem) : Advanced.Query :=
  {body := .select {
    items := items
    source := some (.table "pg_attribute" none [] ns)
    whereClause := some (.binary .and
      (.binary .eq (ref "attrelid") (.cast (str ("pg_temp." ++ name)) ⟨.named none "regclass",[]⟩))
      (.binary (if index == 0 then .gt else .eq) (ref "attnum") (.literal (.int index))))}}

private def packed (fields : List Advanced.Expr) : PLProgram :=
  .returnValue (.cast (.call ["json_build_array"] fields) ⟨.text,[]⟩) .done

private def readBlock (cmd : PLCommand) (dest state : Name) (next : PLProgram) :=
  PLProgram.handled [] (.executeSQL cmd [] (.into false [dest]) .done)
    (.last [.others] (.assign state (ref "sqlstate") .done)) next

private def dropTemp (n : Name) (next : PLProgram) :=
  PLProgram.sqlStatement (.dropView none n false false) next

private def fresh (names : List Name) :=
  names.eraseDups.length == names.length && names.all fun n =>
    plain n && !["attname","atttypid","atttypmod","attrelid","attnum","oid",
      "attcollation","attnotnull","collname"].contains n

private def loadView (q : Advanced.Query) (arg sql : String) (e : Advanced.Expr) : Option ViewDefinition := do
  let .concat (.literal (.text head)) src := e | none
  guard (src == ref arg)
  let .view (.define d) ← single (head ++ sql) | none
  guard (plain d.name && d == ⟨none,d.name,d.aliases,q,false,false,.temporary,[],none,none⟩)
  return d

/-- A symbolic frame records its plan name. At invocation the same
frame checker retains the entire prepared query. -/
inductive Inspection (α : Type := PreparedQuery) where
  | typeName
  | prepared (d : α)
  | firstRow
  | orderedValues
  | records (alias : Name)

private def scan (n : Name) (ordered : Bool) (dest state : Name) (next : PLProgram) : PLProgram :=
  let items := if ordered then [Advanced.SelectItem.expression (jsonAgg (ref "val") (ref "id")) none]
    else [.all none none]
  let q : Advanced.Query := {body := .select {items,source := some (.table n none [] none)}}
  readBlock (.template (.query q)) dest state next

def inspectFrame {α β : Type} (resolvePlan : Advanced.Expr → Option α) (planName : α → Name)
    (resolveView : Advanced.Expr → Option β) (viewName : β → Name)
    (arg : Name) (ds : List PLDeclaration) (body failure : PLProgram) : Option (β × Inspection α) := do
  let .executeSQL (.runtime first) [] .discard next := body | none
  let success := str "00000"
  let state := ref "sqlstate"
  if let [.scalar ⟨k,⟨.text,[]⟩,false,false,none⟩] := ds then
    let d ← resolveView first
    let readType := metadata (viewName d) none 1 [.expression typeLabel none]
    let value := PLProgram.returnValue (.concat (str "00000|") (ref k)) .done
    guard (fresh [arg,k] && failure == .returnValue state .done &&
      next == .intoRows readType true [k] (dropTemp (viewName d) value))
    return (d,.typeName)
  guard (failure == packed [state])
  match ds with
  | [.scalar ⟨label,⟨.text,[]⟩,false,false,none⟩,.scalar ⟨ty,⟨.text,[]⟩,false,false,none⟩,
     .scalar ⟨x,⟨.text,[]⟩,false,false,none⟩,.scalar ⟨s,⟨.text,[]⟩,false,false,some init⟩] =>
    let pre ← resolvePlan first
    let .executeSQL (.runtime input) [] .discard tail := next | none
    let d ← resolveView input
    let descr := metadata (viewName d) (some "pg_catalog") 1 [.expression (ref "attname") none,.expression typeLabel none]
    let result := packed [success,ref label,ref ty,ref s,ref x]
    let .intoRows _ _ _ (.sqlStatement _ (.handled _
      (.executeSQL (.runtime (.literal (.text call))) ..) ..)) := tail | none
    guard ((← single call) == .prepared (.execute (planName pre) []) && fresh [arg,label,ty,x,s] &&
      init == success && tail == .intoRows descr true [label,ty] (dropTemp (viewName d)
        (readBlock (.runtime (str call)) x s (release (planName pre) result))))
    return (d,.prepared pre)
  | [.recordVar row,.scalar ⟨x,⟨t,[]⟩,false,false,none⟩,
     .scalar ⟨s,⟨.text,[]⟩,false,false,some init⟩] =>
    let d ← resolveView first
    guard (fresh [arg,row,x,s] && [TypeName.text,.json].contains t && init == success)
    let ordered := t == .json
    let column := fun n => Advanced.Expr.column (some row) n none
    let descr := metadata (viewName d) none (if ordered then 2 else 1) [
      .expression (ref "attname") none,.expression displayType (some "type"),
      .expression collation (some "collation")]
    let result := packed [success,column "attname",column "type",column "collation",ref s,ref x]
    guard (next == .intoRows descr true [row] (scan (viewName d) ordered x s (dropTemp (viewName d) result)))
    return (d,if ordered then .orderedValues else .firstRow)
  | [.scalar ⟨cols,⟨.json,[]⟩,false,false,none⟩,.scalar ⟨rows,⟨.json,[]⟩,false,false,none⟩,
     .scalar ⟨s,⟨.text,[]⟩,false,false,some init⟩] =>
    let d ← resolveView first
    let descr := metadata (viewName d) none 0 [.expression attributes none]
    let result := packed [success,ref cols,ref s,ref rows]
    let .intoRows _ _ _ (.handled _ (.executeSQL (.template (.query data)) ..) ..) := next | none
    let .select sel := data.body | none
    let some (.table _ (some name) [] none) := sel.source | none
    let aggregate := Advanced.Expr.coalesce [.call ["json_agg"] [.call ["row_to_json"] [ref name]],
      .cast (str "[]") ⟨.json,[]⟩]
    guard (fresh [arg,cols,s,rows] && plain name && init == success &&
      data == {body := .select {items := [.expression aggregate none],source := some (.table (viewName d) (some name) [] none)}} &&
      next == .intoRows descr true [cols] (readBlock (.template (.query data)) rows s (dropTemp (viewName d) result)))
    return (d,.records name)
  | _ => none

def view? (r : Routine) (source : String) : Option (ViewDefinition × Inspection) := do
  let v ← inputs? source
  guard (v.extra == .none && !r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty &&
    r.properties.isEmpty && r.writtenTypes.isEmpty && r.result == .scalar ⟨.text,[]⟩)
  let [⟨some arg,⟨.text,[]⟩,.input⟩] := r.arguments | none
  let .plpgsql (.handled ds b (.last [.others] handler) .done) := r.body | none
  let .query q ← single v.sql | none
  inspectFrame (prepare arg none v) PreparedQuery.name (loadView q arg v.sql) ViewDefinition.name
    arg ds b handler

/-- One pg_attribute row exists for each declared user column.
The ordered scan must have two actual named attributes. The aggregate
over whole rows must bind the table name unambiguously. -/
def readable (site : Inspection) (columns : List OutputColumn) : Bool :=
  !columns.isEmpty && columns.all (fun c => [.bool,.int32,.int64,.text].contains c.type.base) &&
  match site with
  | .typeName => true
  | .firstRow | .prepared _ => columns.length == 1
  | .records alias => !columns.any (·.name == alias)
  | .orderedValues => (columns.map (·.name)) == ["id","val"]

private def emptyNS := ViewDefinitionContract.defaultNamespace [] [] "pg_temp"

structure ViewUse (p : Profile) (r : Routine) (source : String) where
  view : ViewDefinition
  site : Inspection
  program : view? r source = some (view,site)
  created : ViewDefinitionContract.Certificate p [] emptyNS {} view
  address : created.id = ("pg_temp",view.name)
  fresh : created.replaced = false
  reads : readable site (ViewContract.viewColumns view.aliases created.output) = true
  plan : ∀ d, site = .prepared d → ∃ out, Cycle p d true out

private def planUse (p : Profile) (fuel : Nat) (site : Inspection) :
    Option (PLift (∀ d, site = .prepared d → ∃ out, Cycle p d true out)) := do
  match chosen : site with
  | .prepared d =>
    match shape : d.body with
    | .query _ =>
      let cert ← (PreparedContract.checkDefinition p [] d fuel).toOption
      if arity : d.types = [] then
        return ⟨by
          intro other same
          have unique := chosen.symm.trans same
          cases unique
          exact ⟨cert.val,cycle cert.property shape (fun _ => arity)⟩⟩
      none
    | _ => none
  | .typeName | .records _ | .firstRow | .orderedValues => return ⟨by intro d h; have conflict := chosen.symm.trans h; cases conflict⟩

def checkView? (p : Profile) (r : Routine) (source : String) (fuel : Nat) :
    Option (ViewUse p r source) := do
  match program : view? r source with
  | none => none
  | some (view,site) =>
    let created ← (ViewDefinitionContract.check p [] emptyNS {} view fuel).toOption
    if address : created.id = ("pg_temp",view.name) then
      if fresh : created.replaced = false then
        if reads : readable site (ViewContract.viewColumns view.aliases created.output) then
          let plan ← planUse p fuel site
          return ⟨view,site,program,created,address,fresh,reads,plan.down⟩
    none

end SQLean.PLpgSQL.SessionCommand
