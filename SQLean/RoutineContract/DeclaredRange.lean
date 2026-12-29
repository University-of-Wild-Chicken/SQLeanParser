import SQLean.PLpgSQL.PolymorphicOperator
import SQLean.RoutineContract.RecordCall

/-! PostgreSQL resolves the output row of a function in FROM before
planning it. The body receives arguments in declaration order. A
polymorphic tuple descriptor can still see the earlier written order. -/
namespace SQLean.RoutineContract.DeclaredRange
open Advanced SelectContract NamedArguments
open Lean (Json toJson)

def result? (r : Routine) : Option (List OutputColumn) := do
  let outs ← outputColumns? r
  if !outs.isEmpty then return outs
  let t ← match r.result with
    | .scalar t | .setOf t => routineType t
    | _ => none
  guard (UnknownArguments.elementTypes.contains t.unmodified)
  return [⟨r.name,⟨t.unmodified,true⟩,t.defaultCollation⟩]

private def category (p : PolyType) : PolyType :=
  if p.shape == .nonarray || p.shape == .enumType then {p with shape := .element} else p

/-- resolve_polymorphic_tupdesc reads the first actual of each
polymorphic kind. At this stage the call arguments are in source order.
This step is specific to functions returning multiple OUT columns. -/
def observed? (r : Routine) (written : List ScalarType) (p : PolyType) : Option ScalarType :=
  ((inputArgs r).zip written).findSome? fun (arg,t) => do
    guard (category (← polyType? arg.type) == category p)
    return t

inductive Lookup where
  | noArray (item : ScalarType)
  | fields (cols : List OutputColumn)

/-- Derive a declaration's row in the FROM namespace. For reordered
arguments require direct observations or a known element-to-array
conversion, otherwise leave the request open. -/
def lookup? (r : Routine) (types written : List ScalarType)
    (fields : List OutputColumn) : Option Lookup := do
  if fields.length ≤ 1 then return .fields fields
  let outs := outputArgs r
  guard (fields.length == outs.length && types.length == written.length)
  if types == written then return .fields fields
  let mut result := []
  for (out,col) in outs.zip fields do
    if let some p := polyType? out.type then
      let t ← match observed? r written p with
        | some t => pure t
        | none => do
          guard (p.shape == .array)
          let item ← observed? r written {p with shape := .element}
          if item.isArray then return .noArray item
          pure item.asArray
      result := ⟨col.name,⟨t,true⟩,t.defaultCollation⟩ :: result
    else result := col :: result
  return .fields result.reverse

/-- Feed the specialized signature back through the ordinary FROM
binder. A named scalar OUT parameter takes precedence over a table
alias. A caller column alias can still rename either one. -/
def asMember (r : Routine) (fields : List OutputColumn) : TableFunctionResult :=
  match fields with
  | [col] => .scalar (storedOidType col.type.base) ((outputArgs r).head?.bind (·.name))
  | cols => .composite (cols.map fun c =>
      {name := c.name, type := ⟨storedOidType c.type.base,false,false,[]⟩, collation := none})

def scope (r : Routine) (types : List ScalarType) (spec : FunctionTable)
    (fields : List OutputColumn) : Except FunctionTableError SelectContract.Scope :=
  let ns := r.schema.getD "public"
  let f : EffectiveTableFunction := ⟨ns,r.name,false,types.map storedOidType,asMember r fields⟩
  functionTableScope {tableFunctions := [f]} spec
    [.positional [ns,r.name] (types.map fun t => some ⟨t,true⟩) [] [] []]

def projected (spec : FunctionTable) (fields : List OutputColumn) :=
  fields.map OutputColumn.type ++ (if spec.ordinality then [⟨.int64,false⟩] else [])

structure Descriptor (r : Routine) (types : List ScalarType) (spec : FunctionTable)
    (fields : List OutputColumn) where
  visible : SelectContract.Scope
  bound : scope r types spec fields = .ok visible
  typesPreserved : visible.output.map OutputColumn.type = projected spec fields

theorem Descriptor.width (d : Descriptor r ts spec fields) :
    d.visible.output.length = fields.length + (if spec.ordinality then 1 else 0) := by
  have h := congrArg List.length d.typesPreserved
  cases e : spec.ordinality <;> simpa [projected,e] using h

theorem Descriptor.unique (a b : Descriptor r ts spec fields) : a.visible = b.visible :=
  Except.ok.inj (a.bound.symm.trans b.bound)

theorem Descriptor.excludes (d : Descriptor r ts spec fields)
    (failed : scope r ts spec fields = .error e) : False := by
  rw [d.bound] at failed
  contradiction

/-- A mismatched descriptor is an invocation error only if this body
is entered and really emits a row. Here the entire query is a single
row of parameter references, with no filters or set-returning expressions. -/
def direct (r : Routine) : Bool := Id.run do
  unless r.properties.isEmpty && r.defaults.isEmpty do return false
  let .quoted [.query q] := r.body | return false
  let .select s := q.body | return false
  return q == {body := .select {items := s.items}} && !s.items.isEmpty &&
    s.items.all fun | .expression (.parameter (.numbered _)) _ => true | _ => false

variable {r : Routine} {source : String} {call : Call r source} {d : Decision call}

/-- Missing defaults are expanded during planning. Until then an omitted
input cannot justify a slot in a multi-column result's observation list. -/
def written? (call : Call r source) (types : List ScalarType)
    (columns : List OutputColumn) : Option (List ScalarType) := do
  if columns.length ≤ 1 then return types
  if call.cmd.namedArguments.isEmpty then
    guard (call.cmd.arguments.length ≥ types.length)
    return types
  let positions ← positions? r call.cmd
  positions.mapM fun i => types[i]?

structure Request (d : Decision call) where
  spec : FunctionTable
  parsed : declaredRange? r call.tree = some (spec,call.cmd)
  types : List ScalarType
  flags : List Bool
  bound : d.inputs = some (types,flags)
  instance_ : Routine
  specialized : invocationRoutine r (some types) (arrayPolymorphic r) = .ok instance_
  columns : List OutputColumn
  result : result? instance_ = some columns
  written : List ScalarType
  order : written? call types columns = some written

theorem Request.afterBinding (q : Request d) : d.issue = none := by
  apply d.ready.mpr
  simp [q.bound]

theorem Request.unique (a b : Request d) :
    a.types = b.types ∧ a.instance_ = b.instance_ ∧ a.columns = b.columns := by
  have ts := (Prod.mk.inj (Option.some.inj (a.bound.symm.trans b.bound))).1
  have s := a.specialized
  rw [ts] at s
  have eq := Except.ok.inj (s.symm.trans b.specialized)
  have cols := a.result
  rw [eq] at cols
  exact ⟨ts,eq,Option.some.inj (cols.symm.trans b.result)⟩

def request? (d : Decision call) : Option (Request d) := do
  match parsed : declaredRange? r call.tree with
  | none => none
  | some (spec,cmd) =>
    if plain : (recordRange? r call.tree).isNone then
      have same : cmd = call.cmd := by
        have plain := Option.isNone_iff_eq_none.mp plain
        have h := call.shape
        simp [command?,plain,parsed] at h
        exact h
      match bound : d.inputs with
      | some (ts,bs) =>
        match specialized : invocationRoutine r (some ts) (arrayPolymorphic r) with
        | .ok inst =>
          match result : result? inst with
          | some cols =>
            match order : written? call ts cols with
            | some ws => return ⟨spec,same ▸ parsed,ts,bs,bound,inst,specialized,cols,result,ws,order⟩
            | none => none
          | none => none
        | .error _ => none
      | none => none
    none

abbrev Request.lookup (q : Request d) := lookup? r q.types q.written q.columns

/-- A PL/pgSQL program consisting of the two OUT assignments, with an
optional final RETURN. Use its value-level derivation at the original
signature so the row theorem applies to every family binding. -/
structure Assigned (r : Routine) where
  witness : PLpgSQL.PolymorphicEntry.Witness r
  code : PLpgSQL.PolymorphicEntry.Straight r witness.program
  assigns : code.plan.path = .output

/-- After entry, the two OUT variables yield one determinate row.
The value semantics covers every input frame, including SQL NULLs. -/
theorem Assigned.returns (w : Assigned r) (frame : ContainerBody.Frame r σ)
    (binding : OutputShape.Binding r) :
    ∃ row, PLpgSQL.PolymorphicEntry.Returns frame w.witness.program row ∧
      (∀ other, PLpgSQL.PolymorphicEntry.Returns frame w.witness.program other → row = other) ∧
      (OutputShape.outputTypes r).mapM OutputShape.shape? = some (row.map Sigma.fst) := by
  obtain ⟨row,ran,unique,types,_⟩ := w.code.total frame binding
  exact ⟨row,ran,unique,types⟩

inductive OneRow (r inst : Routine) where
  | sql (projection : direct inst = true)
  | plpgsql (assignments : Assigned r)

def oneRow? (r inst : Routine) : Option (OneRow r inst) := do
  if projection : direct inst then return .sql projection
  let w ← PLpgSQL.PolymorphicEntry.certify r
  let .straight code := w.body | none
  if assigns : code.plan.path = .output then
    return .plpgsql ⟨w,code,assigns⟩
  none

/-- Only constant input expressions admitted by NamedArguments reach this
check. The formal positions are important when the array or size is named. -/
private def integer? : Advanced.Expr → Option Int
  | .cast arg _ => Literal.signed? arg
  | .unary .neg (.cast arg _) => (Literal.signed? arg).map Neg.neg
  | e => Literal.signed? e

/-- The matrix constructor has origin 1 and positive, equal row widths by
Literal.HasValue. Its first upper bound is the number of written rows. -/
private def matrix? : Advanced.Expr → Option Nat
  | .array rows => match rows.head? with
    | some (.array _) | some (.cast (.array _) _) => some rows.length
    | _ => none
  | _ => none

private theorem matrix_height (nonempty : rows ≠ []) (typed : ∀ e ∈ rows, Literal.Row e t n) :
    matrix? (.array rows) = some rows.length := by
  cases rows with
  | nil => contradiction
  | cons x xs =>
    have shape := typed x (by simp)
    cases shape with
    | @array _ target _ _ => cases target <;> rfl

private def pushed : ContainerBody.Column r → Option Nat
  | ⟨_,.vector (.push _ _ array)⟩ => some array.index
  | _ => none

inductive Execution where
  | clear
  | overflow
  | dimension
  deriving DecidableEq

open PLpgSQL.PolymorphicEntry

def offset (width : Width) (n : Int) (k : Nat) : Execution :=
  if width.bound < n + k then .overflow else .clear

theorem offset_iff (width : Width) (n : Int) (k : Nat) :
    offset width n k = .overflow ↔ add width (some n) k = .error "22003" := by
  rw [overflow]
  simp [offset]

def offsets (width : Width) (n : Int) (a b : Nat) : Execution :=
  if offset width n a == .overflow then .overflow else offset width n b

theorem offsets_iff (width : Width) (n : Int) (a b : Nat) :
    offsets width n a b = .overflow ↔ addPair width (some n) a b = .error "22003" := by
  rw [pairOverflow]
  unfold offsets offset
  split <;> simp_all <;> omega

/-- A failed scalar addition or a push into a matrix can occur before
PostgreSQL transfers the OUT row. NULL arithmetic and an unselected
append branch cannot cause either failure. -/
def executionAt? (call : Call r source) (types : List ScalarType)
    (flags : List Bool) : Option Execution := do
  if r.body.sql?.isSome then return .clear
  let w ← PLpgSQL.PolymorphicEntry.certify r
  let action ← nullInputAction? r flags
  unless action matches .enterBody do return .clear
  let args := (← positions? r call.cmd).zip call.cmd.arguments
  match w.body with
  | .straight s =>
    let pushesMatrix := fun col => (pushed col).any fun i => ((args.lookup i).bind matrix?).isSome
    if s.program.program.any pushesMatrix then
      return .dimension
    return .clear
  | .selected s =>
    match s.operation with
    | .grow =>
      let some height := (args.lookup 0).bind matrix? | return .clear
      if flags[2]? == some true then return .clear
      let size ← (args.lookup 2).bind integer?
      return if height < size then .dimension else .clear
    | .plus _ | .pair .. =>
      if flags == [true] then return .clear
      -- Let the existing operator exclusion proof report 42883. The
      -- bounded numeric token plus an int4 offset remains within
      -- PostgreSQL's unconstrained numeric precision and scale.
      if let [t] := types then
        if (PLpgSQL.PolymorphicOperator.refute? r t).isSome || t == .numeric [] then
          return .clear
      let width ← match types with
        | [.smallInt] => some Width.i16
        | [.int32] => some Width.i32
        | [.int64] => some Width.i64
        | _ => none
      let n ← (args.lookup 0).bind integer?
      match s.operation with
      | .plus a => return offset width n a
      | .pair a b => return offsets width n a b
      | _ => none
    | _ => return .clear

def execution? (q : Request d) : Option Execution :=
  executionAt? call q.types q.flags

structure Mismatch (q : Request d) (cols : List OutputColumn) where
  differs : cols.map OutputColumn.type ≠ q.columns.map OutputColumn.type
  entered : nullInputAction? r q.flags = some .enterBody
  clear : execution? q = some .clear
  row : OneRow r q.instance_
  valid : RoutineContract.Certificate .basicV37 [] r {routineInvocationTypes := some q.types}

theorem Mismatch.excludes {q : Request d} (m : Mismatch q cols)
    (desc : Descriptor r q.types q.spec cols) :
    desc.visible.output.map OutputColumn.type ≠ projected q.spec q.columns := by
  rw [desc.typesPreserved, projected, projected]
  intro h
  exact m.differs (List.append_cancel_right h)

inductive Outcome (q : Request d) where
  | noArray (item : ScalarType) (seen : q.lookup = some (.noArray item)) (array : item.isArray = true)
  | refused (cols : List OutputColumn) (seen : q.lookup = some (.fields cols))
      (e : FunctionTableError) (state : String)
      (failed : scope r q.types q.spec cols = .error e) (code : e.sqlstate = some state)
  | aborted (cols : List OutputColumn) (seen : q.lookup = some (.fields cols))
      (desc : Descriptor r q.types q.spec cols) (entered : nullInputAction? r q.flags = some .enterBody)
      (valid : RoutineContract.Certificate .basicV37 [] r {routineInvocationTypes := some q.types})
      (reason : Execution) (failed : execution? q = some reason) (bad : reason ≠ .clear)
  | mismatch (cols : List OutputColumn) (seen : q.lookup = some (.fields cols))
      (desc : Descriptor r q.types q.spec cols) (reason : Mismatch q cols)
  | matched (cols : List OutputColumn) (seen : q.lookup = some (.fields cols))
      (desc : Descriptor r q.types q.spec cols) (fits : cols.map OutputColumn.type = q.columns.map OutputColumn.type ∧
        execution? q = some .clear)

def certify? (d : Decision call) : Option ((q : Request d) × Outcome q) := do
  let q ← request? d
  match seen : q.lookup with
  | none => none
  | some (.noArray t) =>
    if array : t.isArray then return ⟨q,.noArray t seen array⟩
    none
  | some (.fields cols) =>
    match check : scope r q.types q.spec cols with
    | .error e =>
      match code : e.sqlstate with
      | some state => return ⟨q,.refused cols seen e state check code⟩
      | none => none
    | .ok visible =>
      if types : visible.output.map OutputColumn.type = projected q.spec cols then
        let desc : Descriptor r q.types q.spec cols := ⟨visible,check,types⟩
        let some ⟨phase,ran⟩ := (execution? q).attach | none
        if clear : phase = Execution.clear then
          have pass : execution? q = some .clear := by rw [ran,clear]
          if same : cols.map OutputColumn.type = q.columns.map OutputColumn.type then
            return ⟨q,.matched cols seen desc ⟨same,pass⟩⟩
          else
            if entered : nullInputAction? r q.flags = some .enterBody then
              if let some row := oneRow? r q.instance_ then
                let valid ← (RoutineContract.check .basicV37 [] r 1024 {routineInvocationTypes := some q.types}).toOption
                return ⟨q,.mismatch cols seen desc ⟨same,entered,pass,row,valid.down⟩⟩
        else
          if entered : nullInputAction? r q.flags = some .enterBody then
            let valid ← (RoutineContract.check .basicV37 [] r 1024 {routineInvocationTypes := some q.types}).toOption
            return ⟨q,.aborted cols seen desc entered valid.down phase ran clear⟩
      none

variable {q : Request d}

def Outcome.issue : Outcome q → Option Diagnostic
  | .noArray .. => some ⟨"postgresql.42704","No array type for the observed element of the output row"⟩
  | .refused _ _ _ code .. => some ⟨"postgresql." ++ code,"Invalid descriptor or alias list for a declared result"⟩
  | .aborted _ _ _ _ _ .overflow .. => some ⟨"postgresql.22003","PL/pgSQL integer addition overflows"⟩
  | .aborted _ _ _ _ _ .dimension .. => some ⟨"postgresql.22000","PL/pgSQL array push requires a vector"⟩
  | .aborted _ _ _ _ _ .clear _ bad => False.elim (bad rfl)
  | .mismatch .. => some ⟨"postgresql.42804","Function output types differ from the planned row descriptor"⟩
  | .matched .. => none

/-- An execution failure precludes both acceptance and a later
transfer error. The ordinary body checker still runs for a clear result. -/
theorem Outcome.ready (out : Outcome q) (ok : out.issue = none) :
    execution? q = some .clear := by
  cases out with
  | matched _ _ _ fits => exact fits.2
  | aborted _ _ _ _ _ reason _ bad =>
    cases reason <;> simp_all [issue]
  | noArray | refused | mismatch => simp [issue] at ok

private def encode (c : OutputColumn) : Json :=
  Json.mkObj [("name",toJson c.name),("type",toJson (UnknownArguments.label c.type.base)),
    ("nullable",toJson c.type.nullable)]

def Outcome.report (o : Outcome q) : Json :=
  let extra := match o with
    | .matched _ _ desc _ | .mismatch _ _ desc _ | .aborted _ _ desc .. =>
      [("visibleColumns",toJson (desc.visible.output.map encode))]
    | _ => []
  let stage := match o with
    | .noArray .. => "output-resolution"
    | .refused .. => "range-binding"
    | .aborted .. => "body-execution"
    | .mismatch .. => "row-transfer"
    | .matched .. => "bound"
  Json.mkObj ([("stage",toJson stage),("withOrdinality",toJson q.spec.ordinality),
    ("rowsFrom",toJson q.spec.rowsFrom),("columns",toJson (q.columns.map encode))] ++
    o.issue.toList.map (fun e => ("sqlstate",toJson (e.code.drop "postgresql.".length).toString)) ++ extra)

end SQLean.RoutineContract.DeclaredRange
