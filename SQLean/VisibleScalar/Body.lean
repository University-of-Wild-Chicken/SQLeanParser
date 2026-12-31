import SQLean.RoutineContract.Spec
import SQLean.VisibleScalar.Window
import SQLean.VisibleScalar.Join

/-! A visible scalar overload can change the type of a result used by a
routine body. Link the complete command to the query chosen for analysis,
then check its single output against the declaration. Installing the
routine and executing its body are separate judgments. -/
namespace SQLean.VisibleScalar.Body
open Advanced SelectContract

private def selectExpr (e : Advanced.Expr) : Advanced.Query :=
  {body := .select {items := [.expression e none]}}

private def header (r : Routine) : Bool :=
  RoutineContract.headerSupported r && r.schema.all (· == "public") &&
    !r.replace && r.arguments.isEmpty && r.properties.isEmpty && r.defaults.isEmpty &&
    match r.result with
    | .procedure => true
    | .scalar t => RoutineContract.signatureType t
    | _ => false

private def projection : Advanced.Query → Bool
  | ⟨.select ⟨[.expression _ alias],none,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
    alias.all RoutineContract.exactIdentifier
  | q@⟨.select ⟨[.expression _ alias],some src,_,[],none,false,[]⟩,[],false,orders,none,none,[],false⟩ =>
    (Composition.permittedSource (some src) || (Join.plan? q).isSome) &&
      alias.all RoutineContract.exactIdentifier && orders.length ≤ 1
  | q@⟨.select ⟨[.expression _ alias],some _,_,_,_,_,_⟩,_,_,_,_,_,_,_⟩ =>
    alias.all RoutineContract.exactIdentifier && ((Grouping.plan? q).isSome || (Window.plan? q).isSome)
  | q@⟨.namedWindows ⟨[.expression _ alias],some _,_,_,_,_,_⟩ _ _,_,_,_,_,_,_,_⟩ =>
    alias.all RoutineContract.exactIdentifier && (Window.plan? q).isSome
  | _ => false

/-- A scalar subquery in a terminal RETURN is checked for exactly one
column. Zero rows can yield null and multiple rows may raise a runtime
cardinality error. Neither changes the static result type. -/
private def returnQuery : Advanced.Expr → Advanced.Query
  | e@(.scalarQuery q) =>
    if let .namedWindows .. := q.body then
      if (Window.plan? q).isSome then q else selectExpr e
    else if let .select {source := some src, ..} := q.body then
      if Composition.permittedSource (some src) || (Join.plan? q).isSome then q else selectExpr e
    else selectExpr e
  | e => selectExpr e

/-- Even a PL/pgSQL block without declarations has a FOUND variable.
Avoid capturing it as a column. Also keep a nullary self call outside
the installed signature inventory. -/
private def independent (routine : Option String) (pl : Bool) : Nat → Advanced.Expr → Bool
  | 0, _ => false
  | fuel+1, e => Id.run do
    -- Composition accepts this leaf only inside a certified row call.
    if let .pgScalar (.recordStar [q]) [] := e then return !(pl && q == "found")
    if let .pgScalar (.recordStar [_,_]) [] := e then return true
    if let .pgScalar (.groupingValue _) args := e then return args.all (independent routine pl fuel)
    if let .countAll := e then return true
    if let .aggregate _ arg _ := e then return independent routine pl fuel arg
    -- The targets and any derived sources accepted here contain only
    -- literals. Continue down the predicate to check variable capture.
    if let some (_,pred) := Join.existsLayer? e then
      return independent routine pl fuel pred
    if pl then
      if e matches .column _ "found" _ | .column (some "found") .. then return false
    if let .call [n] [] := e then
      if routine == some n then return false
    let some f := Composition.frame? e | return false
    return f.slots.all fun slot => independent routine pl fuel slot.expr

inductive Form where
  | quoted (r : Routine)
  | atomic (r : Routine)
  | direct (r : Routine)
  | atomicReturn (r : Routine)
  | returning (e : Advanced.Expr) (target : ScalarType)
  | perform
  | inlineBlock

/-- Only a complete command, RETURN or PERFORM supplies the query.
The terminal program and empty argument list leave no earlier local
assignments, routine parameters or later commands to check. -/
inductive Source : Advanced.Statement → Form → Advanced.Query → Prop where
  | quoted (decl : header r = true)
      (body : r.body.sql? = some (.quoted [.ordinary (.query q)])) :
      Source (.routine r) (.quoted r) q
  | atomic (decl : header r = true)
      (body : r.body.sql? = some (.atomic [.ordinary (.query q)] none)) :
      Source (.routine r) (.atomic r) q
  | direct (decl : header r = true) (scalar : r.result = .scalar t)
      (body : r.body.sql? = some (.directReturn e)) :
      Source (.routine r) (.direct r) (returnQuery e)
  | atomicReturn (decl : header r = true) (scalar : r.result = .scalar t)
      (body : r.body.sql? = some (.atomic [] (some e))) :
      Source (.routine r) (.atomicReturn r) (returnQuery e)
  | returning (decl : header r = true) (scalar : r.result = .scalar t)
      (target : RoutineContract.routineType t = some ty)
      (body : r.body = .plpgsql (.returnValue e .done)) :
      Source (.routine r) (.returning e ty) (returnQuery e)
  | perform (decl : header r = true) (procedure : r.result = .procedure)
      (body : r.body = .plpgsql (.perform e .done)) :
      Source (.routine r) .perform (selectExpr e)
  | inlineBlock : Source (.doBlock (.perform e .done)) .inlineBlock (selectExpr e)
  | performRows (decl : header r = true) (procedure : r.result = .procedure)
      (body : r.body = .plpgsql (.performRows q .done)) :
      Source (.routine r) .perform q
  | inlineRows : Source (.doBlock (.performRows q .done)) .inlineBlock q

structure Site (statement : Advanced.Statement) where
  query : Advanced.Query
  kind : Form
  source : Source statement kind query
  single : projection query = true

variable {statement : Advanced.Statement}

def Site.name (_site : Site statement) : Option String :=
  match statement with
  | .routine r => some r.name
  | _ => none

def Site.form (site : Site statement) : String :=
  match site.kind with
  | .quoted r => if r.result == .procedure then "sql-procedure" else "sql-string"
  | .atomic r => if r.result == .procedure then "sql-atomic-procedure" else "sql-atomic-function"
  | .direct _ => "sql-return"
  | .atomicReturn _ => "sql-atomic-return"
  | .returning .. => "plpgsql-function"
  | .perform => "plpgsql-procedure"
  | .inlineBlock => "do"

def Site.stage (site : Site statement) : String :=
  match site.kind with
  | .returning .. | .perform => "plpgsql-body"
  | .inlineBlock => "plpgsql-inline"
  | _ => "sql-body"

def Site.closed (site : Site statement) : Bool := Id.run do
  if let some w := Window.plan? site.query then
    let pl := site.stage != "sql-body"
    return w.ops.all fun
      | .atom slot => independent site.name pl 256 slot.expr
      | .reference _ label _ => !pl || label != some "found"
      | .apply a _ => !a.args.isEmpty || site.name.isNone || a.fn.name? != site.name
      | _ => true
  unless site.query.body matches .select {source := some _, ..} do return true
  let safe := fun (slot : Composition.Slot) => independent site.name (site.stage != "sql-body") 256 slot.expr
  if let some p := Join.plan? site.query then return p.tasks.all (fun task => safe task.slot)
  if let some p := Grouping.plan? site.query then return p.slots.all safe
  let some (_,f) := Composition.queryFrame? site.query | return false
  return f.slots.all safe

def Site.separate (site : Site statement) (visible : List String) (callee : String) : Bool :=
  site.name.all fun n => n != callee && !visible.contains n

private def routine? (r : Routine) : Option (Site (.routine r)) := do
  if decl : header r = true then
    match sql : r.body.sql? with
    | some (.quoted [.ordinary (.query q)]) =>
      if single : projection q = true then return ⟨q,_,.quoted decl sql,single⟩
      none
    | some (.atomic [.ordinary (.query q)] none) =>
      if single : projection q = true then return ⟨q,_,.atomic decl sql,single⟩
      none
    | some (.directReturn e) =>
      match result : r.result with
      | .scalar _ =>
        if one : projection (returnQuery e) = true then
          return ⟨returnQuery e,_,.direct decl result sql,one⟩
        none
      | _ => none
    | some (.atomic [] (some e)) =>
      match result : r.result with
      | .scalar _ =>
        if one : projection (returnQuery e) = true then
          return ⟨returnQuery e,_,.atomicReturn decl result sql,one⟩
        none
      | _ => none
    | none =>
      match body : r.body, result : r.result with
      | .plpgsql (.returnValue e .done), .scalar t =>
        match target : RoutineContract.routineType t with
        | some ty =>
          if one : projection (returnQuery e) = true then
            return ⟨returnQuery e,.returning e ty,.returning decl result target body,one⟩
          none
        | none => none
      | .plpgsql (.perform e .done), .procedure =>
        return ⟨selectExpr e,.perform,.perform decl result body,rfl⟩
      | .plpgsql (.performRows q .done), .procedure =>
        if one : projection q = true then return ⟨q,_,.performRows decl result body,one⟩
        none
      | _, _ => none
    | _ => none
  else none

def extract? : (s : Advanced.Statement) → Option (Site s)
  | .routine r => routine? r
  | .doBlock (.perform e .done) => some ⟨selectExpr e,.inlineBlock,.inlineBlock,rfl⟩
  | .doBlock (.performRows q .done) =>
    if one : projection q = true then some ⟨q,_,.inlineRows,one⟩ else none
  | _ => none

/-- SQL projects its final SELECT through assignment coercion. PL/pgSQL
checks a scalar RETURN against its slot and ignores a PERFORM result.
When assignment is outside the supported casts, leave it undecided. -/
def Form.fits (col : OutputColumn) : Form → Bool
  | .quoted r | .atomic r | .direct r | .atomicReturn r =>
    RoutineContract.bodyOutputFits r (some [col])
  | .returning e target => PLpgSQL.valueAssignable e (some col.type) target
  | .perform | .inlineBlock => true

structure Certificate (site : Site statement) (visible : List String) (callee : String)
    (cols : List OutputColumn) where
  closed : site.closed = true
  separate : site.separate visible callee = true
  column : OutputColumn
  result : cols = [column]
  assigned : site.kind.fits column = true

def certify? (site : Site statement) (visible : List String) (callee : String)
    (cols : List OutputColumn) : Option (Certificate site visible callee cols) := do
  if closed : site.closed = true then
    if separate : site.separate visible callee = true then
      match result : cols with
      | [column] =>
        if assigned : site.kind.fits column = true then return ⟨closed,separate,column,result,assigned⟩
        none
      | _ => none
    else none
  else none

theorem Certificate.distinct {site : Site statement} (proof : Certificate site visible callee cols)
    (stored : site.name = some name) : name ≠ callee ∧ name ∉ visible := by
  simpa [Site.separate,stored] using proof.separate

end SQLean.VisibleScalar.Body
