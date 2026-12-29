import SQLean.PLpgSQL.InvocationFlow
import SQLean.RoutineContract.Checker

/-! First-use row assignment. The universal checker retains its original
obligation when the selected path, result descriptor or base rows are
unknown. These certificates type a closed residual block at the selected
invocation. No body text, table names or data values are hard-coded. -/
namespace SQLean.PLpgSQL.AssignmentEntry
open Advanced SelectContract
open Lean (Json toJson)

private def ordinary (n : Name) : Bool :=
  localNameValid n && !n.startsWith "$" && !["found","sqlstate","sqlerrm"].contains n

private def only (doc : Json) (keys : List String) : Bool := Id.run do
  let .ok obj := doc.getObj? | return false
  return obj.toList.all (fun (key,_) => keys.contains key)

/-- A singleton int4 descriptor is copied once per iteration. The only
reference in the projection reads the old row before the target receives
its new label. Failure is absorbing, including on a later iteration. -/
structure RecordLoop where
  initial : Name
  field : Name
  alias : Name
  returned : Name
  iterations : Nat

namespace RecordLoop

def count (reverse : Bool) (first stop : Nat) :=
  if reverse then first + 1 - stop else stop + 1 - first

theorem forward (first stop : Nat) :
    count false first stop = if first ≤ stop then stop - first + 1 else 0 := by
  simp only [count,Bool.false_eq_true,ite_false]
  split <;> omega

theorem backward (first stop : Nat) :
    count true first stop = count false stop first := rfl

def descriptor (p : RecordLoop) : Nat → Option Name
  | 0 => some p.initial
  | k+1 => if descriptor p k == some p.field then some p.alias else none

/-- After the second read the descriptor is either stable or already
failed. This bound is independent of the int4 range length. -/
theorem bounded (p : RecordLoop) (n : Nat) :
    p.descriptor n = p.descriptor (min n 2) := by
  have later : ∀ k, p.descriptor (k+2) = p.descriptor 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k+1+2 = (k+2)+1 by omega, descriptor, ih]
      by_cases a : p.initial = p.field <;> by_cases b : p.alias = p.field <;>
        simp [descriptor,a,b]
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [Nat.min_eq_right (by omega), later]

def issue (p : RecordLoop) : Option String :=
  if p.descriptor (min p.iterations 2) == some p.returned then none else some "42703"

end RecordLoop

inductive Shape where
  | recordLoop (trace : RecordLoop)
  | found (taken : Bool)
  | range (lastValue : Option Nat)
  | selected (value : Option Int) (taken : Bool)
  | query (rows : List (Option Int)) (strict stored : Bool)
  | width (columns targets count : Nat) (strict stored : Bool)

structure Residual where
  shape : Shape
  body : PLProgram

private def scalarItem (index : Option (Name × Nat)) : Advanced.SelectItem → Option Advanced.SelectItem
  | .expression (.literal (.int k)) alias => do
    guard (k ≤ 2147483647)
    return .expression (.literal (.int k)) alias
  | .expression (.column none i none) alias => do
    let (n,k) ← index
    guard (i == n)
    -- The implicit target label is the identifier, even after substitution.
    return .expression (.literal (.int k)) (some (alias.getD i))
  | _ => none

/-- A literal row, with at most a constant Boolean filter. Substituting a
loop index into the projection preserves both the type and the field name.
The projection has no command or persistent effect. -/
private def integerRow (q : Advanced.Query) (index : Option (Name × Nat)) :
    Option (Advanced.Query × Bool) := do
  let .select s := q.body | none
  guard (!s.items.isEmpty && q == {body := .select {items := s.items, whereClause := s.whereClause}})
  let taken ← match s.whereClause with
    | none => some true
    | some (.literal (.bool b)) => some b
    | _ => none
  let items ← s.items.mapM (scalarItem index)
  return ({body := .select {items,whereClause := s.whereClause}}, taken)

def lastIndex (reverse : Bool) (first stop : Nat) : Option Nat :=
  if reverse then (if stop ≤ first then some stop else none)
  else if first ≤ stop then some stop else none

theorem lastIndex_some {rev a b x} (h : lastIndex rev a b = some x) :
    x = b ∧ (if rev then b ≤ a else a ≤ b) := by
  cases rev <;> simp [lastIndex] at h ⊢ <;> exact ⟨h.2.symm,h.1⟩

/-- A single unconditional write per iteration needs no unrolling. No
earlier write can feed a later one. An empty range carries the incoming
descriptor to the suffix unchanged. -/
private def transfer (n : Name) (found : Bool) : PLProgram → Option Residual
  | .branch (.column none "found" none) (.intoRows q false [v] .done) .done next => do
    guard (v == n)
    let _ ← integerRow q none
    let .returnValue (.column (some source) _ none) .done := next | none
    guard (source == n)
    return ⟨.found found, if found then .intoRows q false [n] next else next⟩
  | .forRange none i rev (.literal (.int a)) (.literal (.int b)) none
      (.intoRows q false [v] .done) next => do
    guard (v == n && i != n && ordinary i && a ≤ 2147483647 && b ≤ 2147483647)
    let .returnValue (.column (some source) _ none) .done := next | none
    guard (source == n)
    let last := lastIndex rev a b
    let (row,_) ← integerRow q (some (i,b))
    return ⟨.range last, if last.isSome then .intoRows row false [n] next else next⟩
  | _ => none

/-- The loop index, FOUND and the stored integer never enter an
expression. Replay only the descriptor-changing assignments. -/
private def copyLoop? (n : Name) (first : Advanced.Query) (next : PLProgram) : Option Residual := do
  let .select before := first.body | none
  let [.expression (.literal (.int v)) (some init)] := before.items | none
  guard (first == {body := .select {items := before.items}} && v ≤ 2147483647)
  let .forRange none index rev (.literal (.int a)) (.literal (.int b)) none
      (.intoRows q false [target] .done) tail := next | none
  guard (index != n && ordinary index && target == n && a ≤ 2147483647 && b ≤ 2147483647)
  let .select step := q.body | none
  let [.expression (.column (some row) field none) (some label)] := step.items | none
  guard (q == {body := .select {items := step.items}} && row == n)
  let .returnValue (.column (some source) result none) .done := tail | none
  guard (source == n && [init,field,label,result].all localNameValid)
  let p : RecordLoop := ⟨init,field,label,result,RecordLoop.count rev a b⟩
  let body := (List.replicate (min p.iterations 2) q).foldr (fun query rest =>
    PLProgram.intoRows query false [n] rest) tail
  return ⟨.recordLoop p,body⟩

private def descriptor (n : Name) (cmd : PLProgram) : Option Residual := do
  let wrap := fun p => PLProgram.declared [.recordVar n] p .done
  if let .intoRows first false [v] next := cmd then
    guard (n == v)
    let (_,found) ← integerRow first none
    let rest ← transfer n found next <|> copyLoop? n first next
    return ⟨rest.shape, wrap (.intoRows first false [v] rest.body)⟩
  let rest ← transfer n false cmd
  return ⟨rest.shape, wrap rest.body⟩

private def input? (doc : Json) (r : Routine) : Option (Option Name × Option Int) := do
  guard (only doc ["tables","plpgsqlExpectedRecord","routineInvocationArguments","routineInvocationNulls"])
  let argv ← (doc.getObjVal? "routineInvocationArguments" >>= Json.getArr?).toOption
  let [(name,.int v)] ← InvocationFlow.bind r.arguments argv.toList | none
  if let some flags := (doc.getObjVal? "routineInvocationNulls").toOption then
    guard (flags == toJson [v.isNone])
  return (name,v)

/-- IF treats an unknown comparison like FALSE. -/
def above (value : Option Int) (limit : Nat) : Bool :=
  value.any (fun v => decide (v > Int.ofNat limit))

theorem above_iff {value limit} :
    above value limit = true ↔ ∃ v, value = some v ∧ v > Int.ofNat limit := by
  cases value <;> simp [above]

private def positionalExpr : Advanced.SelectItem → Option Advanced.Expr
  | .expression e _ => do
    let ok : Bool := match e with
      | .literal (.int k) | .cast (.literal (.int k)) ⟨.numeric,[]⟩ => k ≤ 2147483647
      | .cast (.literal (.text _)) ⟨.text,[]⟩ => true
      | _ => false
    guard ok
    return e
  | _ => none

/-- Only positional consumption is allowed after relabelling. There is
no field reference whose lookup could change with the synthetic labels. -/
private def positional (n : Name) (many : Bool) (cmd : PLProgram) : Option PLProgram := do
  let (q,tail) ← match cmd with
    | .selectInto vals false [v] none tail => do guard (n == v); pure (localSelect vals none,tail)
    | .intoRows q false [v] tail => do guard (n == v); pure (q,tail)
    | _ => none
  let .select s := q.body | none
  guard (positionalTail n many tail && q == {body := .select {items := s.items}})
  let values ← s.items.mapM positionalExpr
  guard (!values.isEmpty)
  let row ← constructorQuery? values
  return .declared [.recordVar n] (.intoRows row false [n] tail) .done

private def selected (doc : Json) (r : Routine) (n : Name) (cmd : PLProgram) : Option Residual := do
  let (name,value) ← input? doc r
  let .branch (.binary .gt arg (.literal (.int limit))) yes no after := cmd | none
  guard (name != some n && limit ≤ 2147483647)
  guard (arg == .parameter (.numbered 1) || name.any (fun x => arg == .column none x none))
  let many ← match r.result with
    | .setOf ⟨.named none "record",[]⟩ => some true
    | .scalar ⟨.named none "record",[]⟩ => some false
    | _ => none
  guard (after == .done || (many && after == .returnVoid .done))
  let take := above value limit
  return ⟨.selected value take, ← positional n many (if take then yes else no)⟩

/-- Stored cells are PostgreSQL's text output. Require canonical int4
spellings so filtering is comparison of typed values, including NULL. -/
private def cell : Option String → Option (Option Int)
  | none => some none
  | some t => do
    let n ← t.toInt?
    guard (t == toString n && -2147483648 ≤ n && n ≤ 2147483647)
    return some n

private structure Rows where
  width : Nat
  cells : List (List (Option Int))
  stored : Bool

private def literal : Advanced.SelectItem → Option (Option Int)
  | .expression (.literal (.int k)) _ => do guard (k ≤ 2147483647); return some k
  | .expression (.cast .null ⟨.int,[]⟩) _ => some none
  | _ => none

private def columnIn (names : List Name) : Advanced.Expr → Bool
  | .column _ name none => !names.contains name
  | _ => false

private def scan (cat : Catalog) (state : Option MaterializationContract.State)
    (targets : List Name) (q : Advanced.Query) : Option Rows := do
  let .select core := q.body | none
  guard (!core.items.isEmpty && q == {body := .select {items := core.items, source := core.source, whereClause := core.whereClause}, orderBy := q.orderBy})
  let names := "found" :: targets
  guard (q.orderBy.all (fun x => columnIn names x.expr))
  if core.source.isNone then
    let row ← core.items.mapM literal
    let keep ← match core.whereClause with
      | none => some true
      | some (.literal (.bool b)) => some b
      | _ => none
    return ⟨row.length,if keep then [row] else [],false⟩
  let s ← state
  guard (MaterializationContract.legal s && MaterializationContract.catalog s == cat)
  let some (.table name alias [] ns) := core.source | none
  let schema ← ns <|> MaterializationContract.visible s name
  let src ← MaterializationContract.lookup s ⟨schema,name⟩
  -- Verify every supplied cell, even on rejected rows and unused columns.
  guard (src.definition.isNone && src.indexes.isEmpty && src.columns.all (fun c =>
    c.type == ⟨.int,[]⟩ && c.collation.isNone) && src.rows.all (fun row =>
      row.length == src.columns.length && row.all (fun x => (cell x).isSome)))
  guard (core.items.all (fun | .expression e _ => columnIn names e | _ => false))
  let (items,key) ← match core.whereClause with
    | none => pure (core.items,none)
    | some (.binary .eq col (.literal (.int k))) => do
      guard (k ≤ 2147483647 && columnIn names col)
      pure (.expression col :: core.items,some (Int.ofNat k))
    | _ => none
  let projection : Advanced.Query := {body := .select {
    source := some (.table name alias [] (some schema)),items}}
  let rows ← MaterializationContract.resultRows s s.actor projection
  let values ← rows.mapM (fun row => row.mapM cell)
  let matched := match key with
    | none => values
    | some k => (values.filter (fun row => row.head? == some (some k))).map List.tail
  return ⟨core.items.length,matched,true⟩

private def statement (p : PLProgram) : Option (Advanced.Query × Bool × List Name × PLProgram) := do
  match p with
  | .selectInto values strict targets predicate tail =>
    return (localSelect values predicate,strict,targets,tail)
  | .intoRows q strict targets tail => return (q,strict,targets,tail)
  | .forQuery none targets q (.skip .done) tail => return (q,false,targets,tail)
  | _ => none

private def scalar (cat : Catalog) (caller : Caller) (p : PLProgram) : Option Residual := do
  let .declared ds cmd .done := p | none
  let (q,strict,names,tail) ← statement cmd
  let .returnValue (.column none result none) .done := tail | none
  let vars ← ds.mapM fun decl => do
    let .scalar d := decl | none
    guard (ordinary d.name && !d.constant && d.type == ⟨.int,[]⟩)
    guard (d.initializer.all (fun | .literal (.int k) => k ≤ 2147483647 | _ => false))
    pure d
  let locals := vars.map (·.name)
  guard (!names.isEmpty && names.all locals.contains && locals.contains result)
  let rows ← scan cat caller.materialization locals q
  if rows.width != names.length then
    guard (caller.strictMultiAssignment && vars.all (fun d => !d.notNull))
    return ⟨.width rows.width names.length rows.cells.length strict rows.stored,p⟩
  let [d] := vars | none
  guard (d.notNull && d.initializer.isSome && names == [d.name])
  let values ← rows.cells.mapM List.head?
  -- Every possible first row must give the same NULL verdict.
  guard (strict || values.all Option.isNone || values.all Option.isSome)
  return ⟨.query values strict rows.stored,.declared [.scalar {d with notNull := false}] cmd .done⟩

/-- STRICT tests query cardinality before row movement. With no row,
non-STRICT movement supplies NULLs without comparing the query width. -/
def widthError (columns targets count : Nat) (strict : Bool) : Option String :=
  if count == 0 then (if strict then some "P0002" else none)
  else if strict && count > 1 then some "P0003"
  else if columns != targets then some "42804" else none

theorem width_singleton {cols targets} (mismatch : cols ≠ targets) (strict) :
    widthError cols targets 1 strict = some "42804" := by simp [widthError,mismatch]

theorem width_empty (cols targets) : widthError cols targets 0 false = none := rfl

def queryError (strict : Bool) : List (Option Int) → Option String
  | [] => some (if strict then "P0002" else "22004")
  | x :: _ :: _ => if strict then some "P0003" else if x.isNone then some "22004" else none
  | [none] => some "22004"
  | [some _] => none

theorem strict_success {rows} :
    queryError true rows = none ↔ ∃ v, rows = [some v] := by
  cases rows with
  | nil => simp [queryError]
  | cons x xs => cases xs <;> cases x <;> simp [queryError]

private def reduce? (cat : Catalog) (caller : Caller) (schema : String)
    (r : Routine) (p : PLProgram) : Option Residual := do
  guard (RoutineContract.headerSupported r && r.properties.isEmpty && r.defaults.isEmpty &&
    r.typeColumns.isEmpty && r.schema.all (· == "public"))
  let doc ← (Json.parse schema).toOption
  if let .declared [.recordVar n] cmd .done := p then
    guard (ordinary n && n != r.name)
    if caller.expectedRecord.isSome then return ← selected doc r n cmd
    guard (only doc ["tables"] && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩)
    return ← descriptor n cmd
  guard (only doc ["tables","materializationState","plpgsqlStrictMultiAssignment"] && r.arguments.isEmpty && r.result == .scalar ⟨.int,[]⟩)
  scalar cat caller p

def Shape.issue : Shape → Option String
  | .query rows strict _ => queryError strict rows
  | .width columns targets count strict _ => widthError columns targets count strict
  | _ => none

def Shape.agrees (shape : Shape) (code : Option String) : Bool :=
  match shape with
  | .recordLoop p => code == p.issue
  | _ => true

def Shape.fields : Shape → List (String × Json)
  | .recordLoop p => [("rule",toJson "record-loop"),("iterations",toJson p.iterations),
      ("initial",toJson p.initial),("field",toJson p.field),("alias",toJson p.alias),("returned",toJson p.returned)]
  | .found b => [("rule",toJson "found"),("taken",toJson b)]
  | .range v => [("rule",toJson "range"),("lastValue",toJson v)]
  | .selected arg b => [("rule",toJson "positional"),("argument",toJson arg),("taken",toJson b)]
  | .width columns targets count strict _ => [("rule",toJson "strict-width"),("columns",toJson columns),
      ("targets",toJson targets),("matches",toJson count),("strict",toJson strict)]
  | .query rows strict _ => [("rule",toJson "select-into"),("matches",toJson rows.length),("strict",toJson strict)]

def message : String → String
  | "42804" => "Selected row differs from the required tuple descriptor or assignment width"
  | "55000" => "The selected path reads an unassigned record"
  | "42703" => "No such field in the record descriptor at the selected read"
  | "P0002" => "Strict SELECT INTO returned no rows"
  | "P0003" => "Strict SELECT INTO returned multiple rows"
  | _ => "A SQL NULL is assigned to a NOT NULL variable"

def Shape.conditions : Shape → List String
  | .width _ _ _ _ false | .query _ _ false => ["First invocation with stock int4 assignment and the supplied strict_multi_assignment setting."]
  | .width _ _ _ _ true | .query _ _ true => ["The supplied materializationState is the complete visible ordinary-table snapshot at first invocation. The same tables and int4 types resolve in the function. No policies, rules or concurrent changes alter the input rows."]
  | .selected .. => ["The invocation uses the supplied evaluated routineInvocationArguments and caller-supplied descriptor plpgsqlExpectedRecord. The selected positional return is checked against its exact column types."]
  | _ => ["First invocation under stock PL/pgSQL rules. The RECORD is local and no enclosing handler or command changes FOUND or its descriptor."]

/-- In the strict-width case the unrestricted query and the assignments
are typed under permissive movement first. The supplied policy then checks
arity exactly at the point where a source row is moved. -/
def Residual.context (plan : Residual) (ctx : Context) : Context :=
  match plan.shape with
  | .width .. => {ctx with strictMultiAssignment := false}
  | _ => ctx

/-- For table reads the generic typing certificate is separated from the
NOT NULL check on the actual selected cell. A failed descriptor lookup or
mismatched result is preserved as a failure, never treated as a typed row. -/
inductive Checked (ctx : Context) (plan : Residual) : Option String → Prop where
  | typed (body : Compiled .basicV37 (plan.context ctx) ctx.entryLocals plan.body)
      (returns : (!ctx.needsReturn || alwaysReturns plan.body) = true) : Checked ctx plan plan.shape.issue
  | mismatch (failure : checkCompiled .basicV37 (plan.context ctx) 1024 ctx.entryLocals plan.body = .error (.invalid d))
      (kind : d.code = "plpgsql_record_result") (selected : plan.shape matches .selected ..) :
      Checked ctx plan (some "42804")
  | field (failure : checkCompiled .basicV37 (plan.context ctx) 1024 ctx.entryLocals plan.body = .error (.invalid d))
      (kind : ["postgresql.42703","postgresql.55000"].contains d.code = true) :
      Checked ctx plan (some (d.code.drop 11).toString)

structure Witness (cat : Catalog) (caller : Caller) (schema : String) (r : Routine) where
  shape : PLProgram
  parsed : r.body = .plpgsql shape
  ctx : Context
  signature : RoutineContract.plContext? r cat caller = some ctx
  plan : Residual
  reduction : reduce? cat caller schema r shape = some plan
  code : Option String
  proof : Checked ctx plan code
  agrees : plan.shape.agrees code = true

/-- In a field-dependent loop the typed residual and full-length
descriptor evolution must reach the same field lookup verdict. -/
theorem Witness.recordLoop (w : Witness cat caller schema r)
    (h : w.plan.shape = .recordLoop p) :
    w.code = if p.descriptor p.iterations == some p.returned then none else some "42703" := by
  rw [RecordLoop.bounded p p.iterations]
  have exactCode := w.agrees
  rw [h] at exactCode
  exact eq_of_beq exactCode

def check? (cat : Catalog) (caller : Caller) (schema : String) (r : Routine) :
    Option (Witness cat caller schema r) := do
  match parsed : r.body, signature : RoutineContract.plContext? r cat caller with
  | .plpgsql p, some ctx =>
    match reduction : reduce? cat caller schema r p with
    | none => none
    | some plan =>
      let finish := fun {code : Option String} (proof : Checked ctx plan code) =>
        if agrees : plan.shape.agrees code = true then
          some (⟨p,parsed,ctx,signature,plan,reduction,code,proof,agrees⟩ : Witness cat caller schema r)
        else none
      match h : checkCompiled .basicV37 (plan.context ctx) 1024 ctx.entryLocals plan.body with
      | .ok body =>
        if returns : (!ctx.needsReturn || alwaysReturns plan.body) = true then
          return ← finish (.typed body.down returns)
        none
      | .error (.invalid d) =>
        if kind : d.code = "plpgsql_record_result" then
          if selected : plan.shape matches .selected .. then
            return ← finish (.mismatch h kind selected)
        if kind : ["postgresql.42703","postgresql.55000"].contains d.code then
          return ← finish (.field h kind)
        none
      | _ => none
  | _,_ => none

end SQLean.PLpgSQL.AssignmentEntry
