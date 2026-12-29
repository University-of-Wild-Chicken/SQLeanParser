import SQLean.RoutineContract.TableCalls
import SQLean.ViewDefinitionContract.Spec

/-! An ordinary CREATE VIEW whose SELECT list contains calls to one
installed polymorphic SQL routine. PostgreSQL stores the selected argument
numbers with each call, including when two calls name the same parameters
in different orders. Analyze the view without fetching the source rows. -/
namespace SQLean.RoutineContract.PolymorphicViewCalls
open Advanced SelectContract
open Lean (Json toJson)

structure View where
  name : Name
  aliases : List Name
  table : Name
  src : Advanced.From
  items : List Advanced.SelectItem
  order : List Advanced.OrderBy

def view? (stmt : Advanced.Statement) : Option View := do
  let .view (.create schema n aliases q) := stmt | none
  let .select s := q.body | none
  let some src@(.table t alias [] ns) := s.source | none
  guard (schema.getD "public" == "public" && ns.getD "public" == "public" &&
    exactIdentifier n && aliases.all exactIdentifier && exactIdentifier t && alias.all exactIdentifier &&
    q == {body := .select {source := s.source,items := s.items}, orderBy := q.orderBy} &&
    s.items.length ≤ 1600 && s.items.any fun
      | .expression (.call ..) _ | .expression (.namedCall ..) _ => true
      | _ => false)
  return ⟨n,aliases,t,src,s.items,q.orderBy⟩

def View.target (v : View) := ViewContract.target (some "public") v.name

private def operand : Advanced.Expr → Bool
  | .column ns n schema => exactIdentifier n && ns.all exactIdentifier && schema.all exactIdentifier
  | .literal (.int n) => n ≤ 2147483647
  | .literal (.bool _) => true
  | .binary _ a b => operand a && operand b
  | _ => false

def command? (r : Routine) (e : Advanced.Expr) : Option ProcedureCall := do
  let (path,args,labels) ← match e with
    | .call path args => some (path,args,[])
    | .namedCall path xs =>
      some (path,xs.map (·.expression),xs.zipIdx.filterMap fun
        | (.named n _ k,i) => some (i,n,k)
        | _ => none)
    | _ => none
  guard ((path == [r.name] || path == ["public",r.name]) && labels.all (fun x => exactIdentifier x.2.1)
    && args.length ≤ 100 && !args.isEmpty && args.all operand)
  return {schema := some "public",name := r.name,arguments := args,namedArguments := labels}

def plan (v : View) (cmd : ProcedureCall) (alias : Option Name) : TableCalls.Plan :=
  ⟨[],[],cmd.arguments,alias.getD cmd.name,v.table,v.src,[]⟩

/-- Place supplied expressions into declaration order. Missing slots have
to be backed by the corresponding typed Boolean default or a polymorphic
NULL. A NULL contributes no type or collation constraint. -/
def arrange? (r : Routine) (slots : List Nat) (types : List ScalarType) :
    Option (List (Option ScalarType)) := do
  guard (slots.length == types.length)
  let written := slots.zip types
  (List.range (inputArgs r).length).mapM fun i => do
    if let some t := written.lookup i then return some t
    match (NamedArguments.signature r).defaults.lookup i with
    | some .null => return none
    | some (.literal (.bool _)) => return some .bool
    | _ => none

variable {p : Profile} {tables : Catalog} {v : View} {r : Routine}
    {cmd : ProcedureCall} {alias : Option Name}

abbrev Inputs (p : Profile) (tables : Catalog) (v : View) (cmd : ProcedureCall) (alias : Option Name) :=
  TableCalls.Row p tables (plan v cmd alias)

structure Layout (r : Routine) (row : Inputs p tables v cmd alias) where
  syntaxOk : CallContract.namesInOrder cmd = true
  slots : List Nat
  resolved : NamedArguments.positions? r cmd = some slots
  written : slots.length = row.types.length
  unique : slots.Nodup
  raw : List (Option ScalarType)
  rearranged : arrange? r slots row.types = some raw

variable {row : Inputs p tables v cmd alias} {layout : Layout r row}

theorem Layout.determined (a b : Layout r row) : a.slots = b.slots ∧ a.raw = b.raw := by
  have eq := Option.some.inj (a.resolved.symm.trans b.resolved)
  have order := a.rearranged
  rw [eq,b.rearranged] at order
  exact ⟨eq,(Option.some.inj order).symm⟩

/-- The instantiation and the body use exactly the same parameter OIDs.
Exact arguments avoid changing the result collation by an implicit cast. -/
structure Invocation (layout : Layout r row) where
  assignment : UnknownArguments.Assignment r
  actuals : assignment.raw = layout.raw
  params : List ScalarType
  formal : (inputArgs r).mapM (UnknownArguments.resolve? assignment.simple assignment.common) = some params
  fits : (layout.raw.zip params).all (fun (a,t) => a.all (· == t)) = true
  concrete : Routine
  specialized : invocationRoutine r (some params) (arrayPolymorphic r) = .ok concrete
  result : OutputColumn
  declared : DeclaredRange.result? concrete = some [result]
  column : OutputColumn
  projected : row.result? result = some column
  body : Certificate p tables r (TableCalls.caller params)

theorem Invocation.unique (a b : Invocation layout) : a.params = b.params ∧ a.column = b.column := by
  have raw := a.actuals.trans b.actuals.symm
  have ha := a.assignment.checked
  rw [raw] at ha
  have same := Option.some.inj (ha.symm.trans b.assignment.checked)
  have s := a.assignment.simpleRule
  have c := a.assignment.commonRule
  rw [same] at s c
  have simple := s.unique b.assignment.simpleRule
  have common := c.unique b.assignment.commonRule
  have h := a.formal
  rw [simple,common,b.formal] at h
  have params := (Option.some.inj h).symm
  have specialized := a.specialized
  rw [params,b.specialized] at specialized
  have concrete := Except.ok.inj specialized
  have decl := a.declared
  rw [← concrete,b.declared] at decl
  have result : b.result = a.result := by simpa using decl
  have output := b.projected
  rw [result,a.projected] at output
  exact ⟨params,Option.some.inj output⟩

def invoke? (layout : Layout r row) : Option (Invocation layout) := do
  let a ← UnknownArguments.assign? r layout.raw
  if actuals : a.raw = layout.raw then
    match h : (inputArgs r).mapM (UnknownArguments.resolve? a.simple a.common) with
    | some ts =>
      if fits : (layout.raw.zip ts).all (fun (x,t) => x.all (· == t)) then
        match sp : invocationRoutine r (some ts) (arrayPolymorphic r) with
        | .ok inst =>
          match declared : DeclaredRange.result? inst with
          | some [result] =>
            match output : row.result? result with
            | some col =>
              let cert ← (RoutineContract.check p tables r 1024 (TableCalls.caller ts)).toOption
              return ⟨a,actuals,ts,h,fits,inst,sp,result,declared,col,output,cert.down⟩
            | _ => none
          | _ => none
        | _ => none
      none
    | _ => none
  none

inductive Binding (r : Routine) (row : Inputs p tables v cmd alias) where
  | syntaxError (bad : CallContract.namesInOrder cmd = false)
  | unresolved (ok : CallContract.namesInOrder cmd = true)
      (absent : NamedArguments.positions? r cmd = none)
  | conflict (l : Layout r row) (impossible : UnknownArguments.Conflict r l.raw)
  | admitted (l : Layout r row) (app : Invocation l)

def bind? (r : Routine) (row : Inputs p tables v cmd alias) : Option (Binding r row) := do
  if ok : CallContract.namesInOrder cmd then
    match resolved : NamedArguments.positions? r cmd with
    | none => return .unresolved ok resolved
    | some slots =>
      if full : slots.length = row.types.length ∧ slots.Nodup then
        match order : arrange? r slots row.types with
        | some raw =>
          let l : Layout r row := ⟨ok,slots,resolved,full.1,full.2,raw,order⟩
          if let some proof := UnknownArguments.conflict? r raw then return .conflict l proof
          return .admitted l (← invoke? l)
        | none => none
      none
  else return .syntaxError (by simpa using ok)

def Binding.issue : Binding r row → Option String
  | .syntaxError _ => some "42601"
  | .unresolved .. | .conflict .. => some "42883"
  | .admitted .. => none

theorem Binding.success (x : Binding r row) (accepted : x.issue = none) :
    ∃ (l : Layout r row) (a : Invocation l), x = .admitted l a := by
  cases x with
  | admitted l a => exact ⟨l,a,rfl⟩
  | _ => simp [issue] at accepted

def fieldQuery (v : View) (x : Advanced.SelectItem) : Advanced.Query :=
  {body := .select {items := [x], source := some v.src}}

inductive Slot (p : Profile) (tables : Catalog) (v : View) (r : Routine) where
  | field (item : Advanced.SelectItem) (c : OutputColumn)
      (read : SelectValid p tables [] (fieldQuery v item) [c])
  | call (expr : Advanced.Expr) (alias : Option Name) (cmd : ProcedureCall)
      (application : command? r expr = some cmd)
      (row : Inputs p tables v cmd alias) (binding : Binding r row)

def Slot.item : Slot p tables v r → Advanced.SelectItem
  | .field x .. => x
  | .call e a .. => .expression e a

def Slot.issue : Slot p tables v r → Option String
  | .field .. => none
  | .call _ _ _ _ _ b => b.issue

def Slot.column : Slot p tables v r → Option OutputColumn
  | .field _ c _ => some c
  | .call _ _ _ _ _ (.admitted _ a) => some a.column
  | _ => none

def slot? (p : Profile) (tables : Catalog) (v : View) (r : Routine) (item : Advanced.SelectItem) :
    Option {x : Slot p tables v r // x.item = item} := do
  let .expression expr a := item | none
  guard (a.all exactIdentifier)
  if expr matches .column .. then
    guard (operand expr)
    let typed ← (SelectContract.checkQuery p tables [] (fieldQuery v item)).toOption
    match width : typed.output with
    | [c] => return ⟨.field item c (by rw [← width]; exact typed.valid),rfl⟩
    | _ => none
  else
    match src : item with
    | .expression e label =>
      match matchesCall : command? r e with
      | some cmd =>
        let row ← TableCalls.row? p tables (plan v cmd label)
        guard (row.types.all UnknownArguments.elementTypes.contains)
        return ⟨.call e label cmd matchesCall row (← bind? r row),src.symm⟩
      | none => none
    | _ => none

def select? (p : Profile) (tables : Catalog) (v : View) (r : Routine) :
    (xs : List Advanced.SelectItem) → Option {ys : List (Slot p tables v r) // ys.map Slot.item = xs}
  | [] => some ⟨[],rfl⟩
  | item :: more => do
    let x ← slot? p tables v r item
    let xs ← select? p tables v r more
    return ⟨x.val :: xs.val,by simp [x.property,xs.property]⟩

variable {xs : List (Slot p tables v r)}

/-- Bare columns use their own source descriptors. Every other selected
column has a concrete invocation and the static certificate of its body. -/
inductive Source (p : Profile) (tables : Catalog) (v : View) (r : Routine) :
    Advanced.SelectItem → OutputColumn → Prop where
  | field (h : SelectValid p tables [] (fieldQuery v item) [c]) : Source p tables v r item c
  | call {fn : ProcedureCall} (h : command? r e = some fn) (row : Inputs p tables v fn label)
      (l : Layout r row) (a : Invocation l) : Source p tables v r (.expression e label) a.column

theorem Slot.typed (x : Slot p tables v r) (success : x.column = some c) :
    Source p tables v r x.item c := by
  cases x with
  | field item col h =>
    have same := Option.some.inj success
    subst c
    exact .field h
  | call e label cmd app row b =>
    cases b with
    | admitted l a =>
      have same := Option.some.inj success
      subst c
      exact .call app row l a
    | _ => contradiction

theorem selection_typed (selected : xs.mapM Slot.column = some cs) :
    xs.length = cs.length ∧ ∀ (i : Nat) (x : Slot p tables v r) c, xs[i]? = some x → cs[i]? = some c → Source p tables v r x.item c := by
  induction xs generalizing cs with
  | nil => simp at selected; simp [selected]
  | cons x xs ih =>
    cases col : x.column with
    | none => simp [List.mapM_cons,col] at selected
    | some c =>
      cases rest : xs.mapM Slot.column with
      | none => simp [List.mapM_cons,col,rest] at selected
      | some out =>
        have eq : c :: out = cs := by simpa [List.mapM_cons,col,rest] using selected
        subst cs
        have step := ih rest
        constructor
        · simp [step.1]
        · intro i y d
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq]
            rintro rfl rfl
            exact x.typed col
          | succ n =>
            simp only [List.getElem?_cons_succ]
            exact step.2 n y d

/-- Analyze the original output order first. CREATE VIEW aliases are
applied after ORDER BY is bound and may disambiguate repeated labels. -/
inductive Decision (xs : List (Slot p tables v r)) where
  | argument (code : String) (first : xs.findSome? Slot.issue = some code)
  | ordering (cols : List OutputColumn) (selected : xs.mapM Slot.column = some cols)
      (code : String) (bad : TableCalls.order? cols v.order = some (.error code))
  | excess (cols : List OutputColumn) (selected : xs.mapM Slot.column = some cols)
      (keys : List Nat) (ordered : TableCalls.order? cols v.order = some (.ok keys))
      (bad : cols.length < v.aliases.length)
  | duplicate (cols : List OutputColumn) (selected : xs.mapM Slot.column = some cols)
      (keys : List Nat) (ordered : TableCalls.order? cols v.order = some (.ok keys))
      (len : v.aliases.length ≤ cols.length)
      (bad : ¬ ((ViewContract.viewColumns v.aliases cols).map (·.name)).Nodup)
  | created (cols : List OutputColumn) (selected : xs.mapM Slot.column = some cols)
      (keys : List Nat) (ordered : TableCalls.order? cols v.order = some (.ok keys))
      (valid : ViewContract.ColumnsValid v.aliases cols)

def decide? (xs : List (Slot p tables v r)) : Option (Decision xs) := do
  match first : xs.findSome? Slot.issue with
  | some code => return .argument code first
  | none =>
    match selected : xs.mapM Slot.column with
    | some cols =>
      match order : TableCalls.order? cols v.order with
      | some (.error code) => return .ordering cols selected code order
      | some (.ok keys) =>
        if len : v.aliases.length ≤ cols.length then
          if valid : ViewContract.ColumnsValid v.aliases cols then
            return .created cols selected keys order valid
          if bad : ¬ ((ViewContract.viewColumns v.aliases cols).map (·.name)).Nodup then
            return .duplicate cols selected keys order len bad
          none
        else return .excess cols selected keys order (by omega)
      | none => none
    | none => none

def Decision.issue : Decision xs → Option String
  | .argument code _ | .ordering _ _ code _ => some code
  | .excess .. => some "42601"
  | .duplicate .. => some "42701"
  | .created .. => none

def Valid (xs : List (Slot p tables v r)) :=
  ∃ cols keys, xs.mapM Slot.column = some cols ∧
    TableCalls.order? cols v.order = some (.ok keys) ∧ ViewContract.ColumnsValid v.aliases cols

theorem selected_clean (selected : xs.mapM Slot.column = some cs) :
    xs.findSome? Slot.issue = none := by
  induction xs generalizing cs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.column with
    | none => simp [List.mapM_cons,h] at selected
    | some c =>
      have clear : x.issue = none := by
        cases x with
        | field => rfl
        | call _ _ _ _ _ b => cases b <;> first | rfl | contradiction
      cases tail : xs.mapM Slot.column with
      | none => simp [List.mapM_cons,h,tail] at selected
      | some cols => simp [List.findSome?,clear,ih tail]

theorem Decision.accepts (d : Decision xs) : d.issue = none ↔ Valid xs := by
  constructor
  · cases d with
    | created cols sel keys order valid => exact fun _ => ⟨cols,keys,sel,order,valid⟩
    | _ => simp [issue]
  · rintro ⟨cols,keys,sel,order,valid⟩
    cases d with
    | argument code err => rw [selected_clean sel] at err; contradiction
    | ordering _ found _ err =>
      cases Option.some.inj (found.symm.trans sel)
      simp [order] at err
    | excess _ found _ _ err =>
      cases Option.some.inj (found.symm.trans sel)
      exact False.elim (Nat.not_lt.mpr valid.1 err)
    | duplicate _ found _ _ _ err =>
      cases Option.some.inj (found.symm.trans sel)
      exact False.elim (err valid.2.2.2)
    | created => rfl

def namespaceFor (tables : Catalog) (views : ViewContract.Catalog) :=
  ViewDefinitionContract.defaultNamespace tables views "pg_temp"

def successor (v : View) (cols : List OutputColumn) : ViewDefinitionContract.State :=
  {views := [⟨"public",v.name,true,ViewContract.viewColumns v.aliases cols⟩]}

def Stored (xs : List (Slot p tables v r)) : Prop :=
  ∀ cols, xs.mapM Slot.column = some cols → ViewContract.ColumnsValid v.aliases cols →
    ViewDefinitionContract.legal (namespaceFor tables [v.target]) (successor v cols) tables = true

def stored? (xs : List (Slot p tables v r)) : Option (PLift (Stored xs)) := do
  match found : xs.mapM Slot.column with
  | none => return ⟨by intro _ h; rw [found] at h; contradiction⟩
  | some cols =>
    if good : ViewContract.ColumnsValid v.aliases cols →
        ViewDefinitionContract.legal (namespaceFor tables [v.target]) (successor v cols) tables = true then
      return ⟨by
        intro other sel
        cases Option.some.inj (found.symm.trans sel)
        exact good⟩
    none

structure Checked (p : Profile) (tables : Catalog) (r : Routine) (doc : Json) (source : String) where
  registry : SearchPath.Installation r doc
  parsed : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree = none
  tree : Advanced.Statement
  typed : Advanced.parse source = .ok tree
  view : View
  recognized : view? tree = some view
  base : ViewDefinitionContract.legal (namespaceFor tables []) {} tables = true
  ordinary : ViewContract.ordinaryName view.target = true
  free : ViewContract.baseObject tables view.target = false
  slots : List (Slot p tables view r)
  written : slots.map Slot.item = view.items
  storage : Stored slots
  decision : Decision slots

theorem Checked.created (c : Checked p tables r doc source) (ok : c.decision.issue = none) :
    ∃ cols keys, c.view.items.length = cols.length ∧
      (∀ (i : Nat) item col, c.view.items[i]? = some item → cols[i]? = some col →
        Source p tables c.view r item col) ∧
      TableCalls.order? cols c.view.order = some (.ok keys) ∧
      ViewContract.ColumnsValid c.view.aliases cols ∧
      ViewDefinitionContract.legal (namespaceFor tables [c.view.target]) (successor c.view cols) tables = true := by
  obtain ⟨cols,keys,selected,sorted,valid⟩ := c.decision.accepts.mp ok
  obtain ⟨width,typed⟩ := selection_typed selected
  refine ⟨cols,keys,?_,?_,sorted,valid,c.storage cols selected valid⟩
  · simp [← c.written,width]
  · intro i item col found out
    rw [← c.written,List.getElem?_map] at found
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp found
    exact typed i x col h out

def check? (p : Profile) (tables : Catalog) (r : Routine) (doc : Json) (source : String) :
    Option (Checked p tables r doc source) := do
  let fields ← doc.getObj?.toOption
  guard (fields.toList.all (fun x => ["tables","collations","routineRegistry","routineNamedCall"].contains x.1) &&
    fields.contains "tables" && fields.contains "routineRegistry" &&
    fields.get? "routineNamedCall" == some (toJson source) && r.body.sql?.isSome &&
    (r.result matches .scalar _) && !anonymousSqlRecord r && hasPolySignature r && polyResultDeducible r &&
    r.arguments.all (·.mode == .input) && SQLDefinition.polyDefaults r &&
    !tables.isEmpty && ViewContract.inventoryValid tables [] && tables.all (·.name != r.name))
  let registry ← SearchPath.installation? r doc
  let parsed ← (PostgresGrammar.parse source).toOption
  if raw : PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree = none then
    match typed : Advanced.parse source with
    | .ok tree =>
      match shape : view? tree with
      | some v =>
        if ready : ViewDefinitionContract.legal (namespaceFor tables []) {} tables = true ∧
            ViewContract.ordinaryName v.target = true ∧ ViewContract.baseObject tables v.target = false then
          let slots ← select? p tables v r v.items
          let storage ← stored? slots.val
          return ⟨registry,parsed,raw,tree,typed,v,shape,ready.1,ready.2.1,ready.2.2,slots.val,slots.property,
            storage.down,← decide? slots.val⟩
        none
      | none => none
    | _ => none
  none

def Binding.report : Binding r row → List (String × Json)
  | .syntaxError _ => [("stage",toJson "argument-order")]
  | .unresolved .. => [("stage",toJson "lookup")]
  | .conflict l _ => [("stage",toJson "types"),("positions",toJson (l.slots.map Nat.succ))]
  | .admitted l a => [("stage",toJson "body"),("positions",toJson (l.slots.map Nat.succ)),
      ("parameterTypes",toJson (a.params.map UnknownArguments.label))]

def Decision.fields : Decision xs → List (String × Json)
  | .argument .. => [("stage",toJson "arguments")]
  | .ordering .. => [("stage",toJson "order")]
  | .excess .. => [("stage",toJson "aliases")]
  | .duplicate .. => [("stage",toJson "names")]
  | .created cols _ keys _ _ =>
    [("stage",toJson "created"),("sortPositions",toJson keys),
      ("columns",toJson ((ViewContract.viewColumns v.aliases cols).map fun c =>
        (TableCalls.column c).setObjVal! "nullable" (toJson c.type.nullable)))]

def Checked.report (c : Checked p tables r doc source) : Json :=
  let calls := c.slots.zipIdx.filterMap fun
    | (.field ..,_) => none
    | (.call _ _ _ _ _ b,i) => some (Json.mkObj (("target",toJson (i+1)) :: b.report))
  Json.mkObj ([("view",toJson c.view.name),("schema",toJson "public"),("table",toJson c.view.table),
    ("function",toJson r.name),("calls",toJson calls)] ++ c.decision.fields)

/-- Direct VIEW input and the declaration-first API share the same proof.
The SQL text supplied by the registry must actually certify the single
declaration and the canonical view must parse back to the input tree. -/
structure Direct (p : Profile) (tables : Catalog) (cmd : ViewStatement) (doc : Json) where
  routine : Routine
  check : Checked p tables routine
    (doc.setObjVal! "routineNamedCall" (toJson (renderPostgres (.view cmd)))) (renderPostgres (.view cmd))
  same : (check.tree == .view cmd) = true

def direct? (p : Profile) (tables : Catalog) (cmd : ViewStatement) (doc : Json) :
    Option (Direct p tables cmd doc) := do
  guard ((doc.getObjVal? "routineNamedCall").isOk == false)
  let .ok (some (reg,[source])) := CallContract.decodeState doc.compress | none
  let [r] := reg.definitions | none
  let _ ← NamedArguments.sqlSource? source r
  let sql := renderPostgres (.view cmd)
  let c ← check? p tables r (doc.setObjVal! "routineNamedCall" (toJson sql)) sql
  if same : (c.tree == .view cmd) = true then return ⟨r,c,same⟩
  none

def conditions := [
  "The singleton public routine registry, supplied ordinary tables and collation identities are complete. The stock pg_catalog precedes public.",
  "Assume sufficient privileges, the stock SQL handler, and no additional casts, operators, hooks or temporary objects. Row data, execution effects and locale-specific ordering remain external.",
  "CREATE VIEW targets a fresh public name. The supplied tables close public relation and row-type names. No conflicting standalone type or unlisted index exists. The role has CREATE on public.",
  "Function parameters and result columns report unmodified type identities. The view stores nullable columns. Row values and later use of the view are outside this check."]

end SQLean.RoutineContract.PolymorphicViewCalls
