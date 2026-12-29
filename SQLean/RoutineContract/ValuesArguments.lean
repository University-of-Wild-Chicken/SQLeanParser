import SQLean.RoutineContract.NamedLiterals

/-! A single derived VALUES relation supplies typed routine arguments.
Resolve each column vertically, before considering the function signature.
An unknown literal in VALUES can therefore acquire a different type than
the same literal written directly as a function argument. -/
namespace SQLean.RoutineContract.NamedArguments.ValuesArguments
open Advanced SelectContract UnknownArguments
open Lean (Json toJson)

private def input (v : Value) : ScalarInput :=
  match v.type with
  | none => .unknown v.isNull
  | some t => .known ⟨t,v.isNull⟩

/-- The admitted conversions preserve NULL flags. Raw strings require a
text destination. Do not assume that an arbitrary spelling parses at a
numeric or array destination. -/
private def converts (t : ScalarType) (v : Value) : Bool :=
  acceptsInput (input v) t && (v.type.isSome || v.isNull || t == .text || t == .varchar [])

structure Column (cells : List Advanced.Expr) where
  args : List Value
  readCells : cells.mapM Literal.value? = some args
  type : ScalarType
  selected : conditionalBase (args.map input) = some type
  coerced : ∀ v ∈ args, converts type v = true
  nulls : Array Bool
  flags : nulls = (args.map Value.isNull).toArray

theorem aligned {es : List Advanced.Expr} {vs : List Value}
    {f : Advanced.Expr → Option Value} (checked : es.mapM f = some vs) :
    es.length = vs.length ∧ ∀ e v, (e,v) ∈ es.zip vs → f e = some v := by
  revert vs
  induction es with
  | nil =>
    intro vs h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst vs
    simp
  | cons x xs ih =>
    intro vs h
    rw [List.mapM_cons] at h
    cases a : f x with
    | none => simp [a] at h
    | some y =>
      cases b : xs.mapM f with
      | none => simp [a,b] at h
      | some ys =>
        simp [a,b] at h
        subst vs
        obtain ⟨size,typed⟩ := ih b
        exact ⟨congrArg Nat.succ size,by
          intro e v mem
          rcases List.mem_cons.mp mem with eq | tail
          · cases eq; exact a
          · exact typed _ _ tail⟩

/-- Every original cell has a literal derivation and a conversion to
the selected column type. Its NULL flag is retained at its row index. -/
theorem Column.typed (c : Column cells) :
    cells.length = c.args.length ∧
    ∀ e v, (e,v) ∈ cells.zip c.args → Literal.HasValue e v ∧
      acceptsInput (input v) c.type = true := by
  obtain ⟨len,read⟩ := aligned c.readCells
  refine ⟨len,?_⟩
  intro e v h
  have mem := (List.of_mem_zip h).2
  exact ⟨Literal.sound (read e v h),(Bool.and_eq_true _ _ |>.mp (c.coerced v mem)).1⟩

theorem Column.unique (a b : Column cells) : a.type = b.type ∧ a.nulls = b.nulls := by
  have same := Option.some.inj (a.readCells.symm.trans b.readCells)
  have sel := a.selected
  rw [same] at sel
  exact ⟨Option.some.inj (sel.symm.trans b.selected),by rw [a.flags,b.flags,same]⟩

/-- The compact caller can carry one bit if every cell agrees.
A row-indexed caller reads exactly one bit at the supplied position. -/
def Column.flag? (c : Column cells) (row : Option Nat) : Option Bool := do
  if let some i := row then c.nulls[i]?
  else
    let first ← c.nulls[0]?
    guard (c.nulls.all (· == first))
    return first

theorem Column.atRow (c : Column cells) (i : Nat) :
    c.flag? (some i) = c.args[i]?.map Value.isNull := by
  simp [flag?,c.flags]

theorem Column.uniform (c : Column cells) (same : c.flag? none = some b) :
    ∀ v ∈ c.args, v.isNull = b := by
  simp [flag?,guard,Option.bind_eq_some_iff,Alternative.failure,c.flags] at same
  intro v hv
  grind

private def column? (cells : List Advanced.Expr) : Option (Column cells) := do
  match read : cells.mapM Literal.value? with
  | none | some [] => none
  | some (v :: vs) =>
    match sel : conditionalBase ((v :: vs).map input) with
    | none => none
    | some t =>
      if cast : (v :: vs).all (converts t) then
        return ⟨_,read,t,sel,List.all_eq_true.mp cast,_,rfl⟩
      none

structure Table where
  alias : Name
  names : List Name
  rows : List (List Advanced.Expr)
  distinct : names.Nodup
  filled : rows ≠ []
  rectangular : ∀ row ∈ rows, row.length = names.length

/-- The whole relation is checked, including columns not mentioned in
the target. The source admits no WHERE, LIMIT or other row filter. -/
def table? (tree : Advanced.Statement) : Option Table := do
  let .query q := tree | none
  let .select s := q.body | none
  let some (.derived sub alias names lateral) := s.source | none
  let .values rows := sub.body | none
  guard (q == {body := .select {items := s.items, source := s.source}} &&
    sub == {body := .values rows} && !lateral && exactIdentifier alias &&
    names.all exactIdentifier && !names.isEmpty && names.length ≤ 1600)
  if distinct : names.Nodup then
    if filled : rows ≠ [] then
      if shape : rows.all (fun row => decide (row.length = names.length)) then
        return ⟨alias,names,rows,distinct,filled,
          fun row h => of_decide_eq_true (List.all_eq_true.mp shape row h)⟩
  none

def Table.cells (t : Table) (i : Fin t.names.length) : List Advanced.Expr :=
  t.rows.attach.map fun row => row.val[i.val]'(by rw [t.rectangular _ row.property]; exact i.isLt)

theorem Table.height (t : Table) (i : Fin t.names.length) :
    (t.cells i).length = t.rows.length := by simp [cells]

structure Field (t : Table) where
  index : Fin t.names.length
  column : Column (t.cells index)

def Field.name (f : Field t) := t.names[f.index]

def Field.value? (f : Field t) (i : Option Nat) : Option Value :=
  (f.column.flag? i).map fun b => ⟨some f.column.type,b⟩

theorem Field.unique (a b : Field t) (same : a.name = b.name) : a.value? k = b.value? k := by
  cases a with | mk i x =>
    cases b with | mk j y =>
      have idx : i = j := Fin.ext (t.distinct.eq_of_getElem_eq i.isLt j.isLt same)
      subst j
      obtain ⟨ty,flag⟩ := x.unique y
      simp [value?,Column.flag?,ty,flag]

def fields? (t : Table) : Option (List (Field t)) :=
  (List.finRange t.names.length).mapM fun i => do return ⟨i,← column? (t.cells i)⟩

structure Scope (tree : Advanced.Statement) where
  table : Table
  parsed : table? tree = some table
  fields : List (Field table)
  typed : fields? table = some fields

def scope? (tree : Advanced.Statement) : Option (Scope tree) := do
  match parsed : table? tree with
  | none => none
  | some table =>
    match typed : fields? table with
    | none => none
    | some fields => return ⟨table,parsed,fields,typed⟩

def Scope.report (s : Scope tree) : Json :=
  Json.mkObj [("alias",toJson s.table.alias),("rows",toJson s.table.rows.length),
    ("columns",toJson (s.fields.map fun f =>
      Json.mkObj [("name",toJson f.name),("type",toJson (label f.column.type)),
        match f.column.flag? none with
        | some flag => ("isNull",toJson flag)
        | none => ("nulls",toJson f.column.nulls)]))]

structure Row (tree : Advanced.Statement) where
  scope : Scope tree
  index : Fin scope.table.rows.length

def Row.offset (row : Row tree) : Nat := row.index.val

inductive Actual (tree : Advanced.Statement) (index : Option Nat) : Advanced.Expr → Value → Prop where
  | literal (h : Literal.HasValue e v) : Actual tree index e v
  | reference (s : Scope tree) (f : Field s.table) (member : f ∈ s.fields)
      (qualified : q = none ∨ q = some s.table.alias)
      (value : f.value? index = some v) :
      Actual tree index (.column q f.name none) v

  | append (stock : builtinName path = some "array_append")
      (first : Actual tree index x a) (last : Actual tree index y b)
      (element : a.type = some t) (scalar : scalarElements.contains t = true)
      (overload : arrayCallOverload "array_append" [.known ⟨t.asArray,false⟩,input b] =
        some ⟨[t.asArray,t],t.asArray⟩) :
      Actual tree index (.call path [.array [x],y]) ⟨some t.asArray,false⟩

private def leaf? (tree : Advanced.Statement) (row : Option (Row tree)) (e : Advanced.Expr) :
    Option {v // Actual tree (row.map Row.offset) e v} :=
  match e with
  | .column q name none => do
    let s ← match row with
      | none => scope? tree
      | some r => some r.scope
    if qualified : q = none ∨ q = some s.table.alias then
      let f ← s.fields.attach.find? (fun f => f.val.name == name)
      if same : f.val.name = name then
        match val : f.val.value? (row.map Row.offset) with
        | none => none
        | some v => return ⟨v,same ▸ Actual.reference s f.val f.property qualified val⟩
    none
  | expr => do
    let l ← Literal.derive? expr
    return ⟨_,.literal l.property⟩

/-- The rank-one constructor packs one typed element, even for SQL
NULL. An exact stock append returns a non-null array of the same type.
A multidimensional array or an unknown element needs other evidence. -/
def deriveAt? (tree : Advanced.Statement) (row : Option (Row tree)) (e : Advanced.Expr) :
    Option {v // Actual tree (row.map Row.offset) e v} :=
  match e with
  | .call path [.array [x],y] => do
    if stock : builtinName path = some "array_append" then
      let a ← leaf? tree row x
      let b ← leaf? tree row y
      match element : a.val.type with
      | some t =>
        if scalar : scalarElements.contains t then
          if h : arrayCallOverload "array_append" [.known ⟨t.asArray,false⟩,input b.val] =
              some ⟨[t.asArray,t],t.asArray⟩ then
            return ⟨_,.append stock a.property b.property element scalar h⟩
        none
      | none => none
    else none
  | other => leaf? tree row other

def actualAt? (tree : Advanced.Statement) (row : Option (Row tree)) (e : Advanced.Expr) :=
  (deriveAt? tree row e).map Subtype.val

def actual? (tree : Advanced.Statement) := actualAt? tree none

theorem sound (h : actualAt? tree row e = some v) : Actual tree (row.map Row.offset) e v := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact a.property

/-- Resolve expressions in written order before lookup against the
declaration. An unqualified column can denote a whole row if it is the
name of the relation itself. A qualified missing attribute can invoke
functional notation. Leave both cases to a broader namespace checker. -/
inductive Missing (t : Table) : Advanced.Expr → String → Prop where
  | relation (absent : q ≠ t.alias) :
      Missing t (.column (some q) n none) "42P01"
  | attribute (absent : n ∉ t.names) (notRow : n ≠ t.alias) :
      Missing t (.column none n none) "42703"

structure ReferenceFailure (tree : Advanced.Statement) (args : List Advanced.Expr) where
  scope : Scope tree
  prior : List Advanced.Expr
  bad : Advanced.Expr
  rest : List Advanced.Expr
  split : args = prior ++ bad :: rest
  earlier : ∀ i : Fin scope.table.rows.length,
    (prior.mapM (actualAt? tree (some ⟨scope,i⟩))).isSome = true
  state : String
  reason : Missing scope.table bad state

private def referenceFailure? (tree : Advanced.Statement) (args : List Advanced.Expr) :
    Option (ReferenceFailure tree args) := do
  let s ← scope? tree
  let first : Fin s.table.rows.length := ⟨0,Nat.pos_of_ne_zero (fun h => s.table.filled (List.length_eq_zero_iff.mp h))⟩
  let i := args.findIdx (fun e => (actualAt? tree (some ⟨s,first⟩) e).isNone)
  guard (i < args.length)
  let before := args.take i
  if allRows : (List.finRange s.table.rows.length).all
      (fun k => (before.mapM (actualAt? tree (some ⟨s,k⟩))).isSome) then
    have earlier := fun k => List.all_eq_true.mp allRows k (List.mem_finRange k)
    match split : args.drop i with
    | .column (some q) n none :: rest =>
      if absent : q ≠ s.table.alias then
        return ⟨s,before,_,rest,by rw [← split]; exact (List.take_append_drop i args).symm,
          earlier,_,.relation absent⟩
      none
    | .column none n none :: rest =>
      if absent : n ∉ s.table.names then
        if single : n ≠ s.table.alias then
          return ⟨s,before,_,rest,by rw [← split]; exact (List.take_append_drop i args).symm,
            earlier,_,.attribute absent single⟩
      none
    | _ => none
  none

def ReferenceFailure.report (f : ReferenceFailure tree args) : Json :=
  Json.mkObj [("stage",toJson "values-reference"),("index",toJson f.prior.length),
    ("sqlstate",toJson f.state),("valuesSource",f.scope.report)]

/-- Restrict negative common-type decisions to stock numeric, Boolean,
text and their arrays. Distinct categories fail during selection, while
incompatible array element types fail in the later coercion step. -/
private def simpleType (t : ScalarType) : Bool :=
  [.smallInt,.int32,.int64,.numeric [],.bool,.text].contains t

private def simple (v : Value) : Bool :=
  v.type.any fun t => match t with | .array a => simpleType a | _ => simpleType t

structure Mismatch (tree : Advanced.Statement) where
  table : Table
  parsed : table? tree = some table
  complete : ∀ row ∈ table.rows, (row.mapM Literal.value?).isSome = true
  index : Fin table.names.length
  earlier : ∀ i ∈ (List.finRange table.names.length).take index.val,
      (column? (table.cells i)).isSome = true
  args : List Value
  read : (table.cells index).mapM Literal.value? = some args
  closed : ∀ v ∈ args, simple v = true
  conflict : conditionalBase (args.map input) = none

theorem Mismatch.noColumn (m : Mismatch tree) :
    ¬Nonempty (Column (m.table.cells m.index)) := by
  rintro ⟨c⟩
  have same := Option.some.inj (c.readCells.symm.trans m.read)
  have selected := c.selected
  rw [same,m.conflict] at selected
  contradiction

def Mismatch.state (m : Mismatch tree) : String :=
  if m.args.all (fun v => v.type.any (·.isArray)) then "42846" else "42804"

private def mismatch? (tree : Advanced.Statement) : Option (Mismatch tree) := do
  match parsed : table? tree with
  | none => none
  | some t =>
    if complete : t.rows.all (fun row => (row.mapM Literal.value?).isSome) then
      let order := List.finRange t.names.length
      let k := order.findIdx (fun i => (column? (t.cells i)).isNone)
      if inBounds : k < t.names.length then
        let i := (⟨k,inBounds⟩ : Fin t.names.length)
        if prior : (order.take k).all (fun j => (column? (t.cells j)).isSome) then
          match read : (t.cells i).mapM Literal.value? with
          | none => none
          | some args =>
            if closed : args.all simple then
              if conflict : conditionalBase (args.map input) = none then
                return ⟨t,parsed,List.all_eq_true.mp complete,i,List.all_eq_true.mp prior,
                  args,read,List.all_eq_true.mp closed,conflict⟩
            none
    none

inductive Failure (tree : Advanced.Statement) (args : List Advanced.Expr) where
  | mismatch (m : Mismatch tree)
  | reference (r : ReferenceFailure tree args)

def failure? (tree : Advanced.Statement) (args : List Advanced.Expr) :
    Option (Failure tree args) := do
  if let some err := referenceFailure? tree args then return .reference err
  return .mismatch (← mismatch? tree)

def Failure.state : Failure tree args → String
  | .reference r => r.state
  | .mismatch m => m.state

def Failure.report : Failure tree args → Json
  | .reference r => r.report
  | .mismatch m =>
    Json.mkObj [("stage",toJson "values-type"),("index",toJson m.index.val),
      ("sqlstate",toJson m.state),("types",toJson (m.args.filterMap (fun v => v.type.map label)))]

end SQLean.RoutineContract.NamedArguments.ValuesArguments
