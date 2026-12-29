import SQLean.RoutineContract.NamedRangeCalls
import SQLean.RoutineContract.GuardedOutput

/-! A numeric range argument fixes a nominal family. In compatible
signatures, every accompanying scalar or array has to coerce to *that*
subtype. Widening the range itself is not a candidate. A second target
in the same SELECT can have a completely different specialization. -/
namespace SQLean.RoutineContract.NumericRangeCalls
open Advanced SelectContract
open NamedRangeCalls (Role)
open Lean (Json toJson)

structure Installed where
  name : Name
  multi : Name
  diff : Nat
  deriving DecidableEq, Repr

private def plain (s : Name) : Bool :=
  exactIdentifier s && s.toList.head?.any Char.isAlpha &&
    s.toList.all (fun c => c.isAlphanum || c == '_') && s.toLower == s &&
    (PostgresGrammar.Generated.keyword s).isNone

/-- Use the static CREATE TYPE transition for both names, the btree
operator class and the optional stock subtype difference function. -/
def installed? (source : String) : Option Installed := do
  let raw ← (PostgresGrammar.parse source).toOption
  guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
  let .structuredType cmd@(.range path _) ← (Advanced.parse source).toOption | none
  let .ok (.range n a m b 701 3123 none diff constructors) ← InitialCatalog.TypeCreation.check cmd | none
  guard ((path == [n] || path == ["public",n]) && plain n && plain m && n != m &&
    a == "_" ++ n && b == "_" ++ m && (diff == 0 || diff == 219) &&
    [n,a,m,b].all (fun k => !InitialCatalog.routineNames.contains k && !InitialCatalog.catalogNames.contains k) &&
    constructors.contains "range_constructor2" && constructors.contains "range_constructor3")
  return ⟨n,m,diff⟩

inductive Family where
  | int4 | int8 | num | custom (f : Installed)
  deriving DecidableEq, Repr

def Family.subtype : Family → ScalarType
  | .int4 => .int32
  | .int8 => .int64
  | .num => .numeric []
  | .custom _ => .doublePrecision

theorem Family.closedAdd (f : Family) :
    OutputShape.Guarded.ClosedAdd f.subtype f.subtype := by
  cases f <;> rfl

def Family.label (f : Family) : Role → String
  | .span => match f with
    | .int4 => "int4range" | .int8 => "int8range" | .num => "numrange" | .custom k => k.name
  | .multi => match f with
    | .int4 => "int4multirange" | .int8 => "int8multirange" | .num => "nummultirange" | .custom k => k.multi
  | .point => match f with
    | .int4 => "integer" | .int8 => "bigint" | .num => "numeric" | .custom _ => "double precision"
  | .vector => match f with
    | .int4 => "integer[]" | .int8 => "bigint[]" | .num => "numeric[]" | .custom _ => "double precision[]"
  | .flag => "boolean" | .text => "text"

def family? (f : Installed) (path : List Name) : Option Family := do
  if path == [f.name] || path == ["public",f.name] then return .custom f
  match ← builtinName path with
  | "int4range" => return .int4
  | "int8range" => return .int8
  | "numrange" => return .num
  | _ => none

variable {r : Routine} {b : NamedRangeCalls.Binding}

/-- Extend the single-input range judgment with reads of scalar and
array parameters. Every cell in an ARRAY constructor must be a point
in the same family as the bound range. -/
inductive Typed (r : Routine) (b : NamedRangeCalls.Binding) : Advanced.Expr → Role → Prop where
  | basic (h : NamedRangeCalls.Typed r b x t) : Typed r b x t
  | scalar (h : OutputShape.inputShape r x = some (.elem b.compatible)) : Typed r b x .point
  | array (h : OutputShape.inputShape r x = some (.array b.compatible)) : Typed r b x .vector
  | index (h : OutputShape.inputShape r x = some (.array b.compatible)) (small : n ≤ 2147483647) :
      Typed r b (.subscript x [.index (.literal (.int n))]) .point
  | add (left : Typed r b x .point) (right : Typed r b y .point)
      (closed : ∀ f : Family, OutputShape.Guarded.ClosedAdd f.subtype f.subtype) :
      Typed r b (.binary .add x y) .point
  | vector (ne : xs ≠ []) (cells : ∀ x ∈ xs, Typed r b x .point) : Typed r b (.array xs) .vector

abbrev Derived (r : Routine) (b : NamedRangeCalls.Binding) (x : Advanced.Expr) := {t : Role // Typed r b x t}

def atom? (r : Routine) (b : NamedRangeCalls.Binding) (x : Advanced.Expr) : Option (Derived r b x) := do
  if h : OutputShape.inputShape r x = some (.elem b.compatible) then return ⟨.point,.scalar h⟩
  if h : OutputShape.inputShape r x = some (.array b.compatible) then return ⟨.vector,.array h⟩
  match hx : x with
  | .subscript a [.index (.literal (.int n))] =>
    if h : OutputShape.inputShape r a = some (.array b.compatible) ∧ n ≤ 2147483647 then
      return ⟨.point,hx.symm ▸ Typed.index h.1 h.2⟩
    none
  | _ => pure ()
  let d ← NamedRangeCalls.atom? r b x
  return ⟨d.val,.basic d.property⟩

private def cells? (r : Routine) (b : NamedRangeCalls.Binding) : (xs : List Advanced.Expr) →
    Option (PLift (∀ x ∈ xs, Typed r b x .point))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let ⟨.point,first⟩ ← atom? r b x | none
    let rest ← cells? r b xs
    return ⟨by
      intro y hy
      rcases List.mem_cons.mp hy with same|later
      · subst y; exact first
      · exact rest.down y later⟩

def infer? (r : Routine) (b : NamedRangeCalls.Binding) (e : Advanced.Expr) : Option (Derived r b e) := do
  match eq : e with
  | .binary .add x y =>
    let ⟨.point,l⟩ ← atom? r b x | none
    let ⟨.point,h⟩ ← atom? r b y | none
    return ⟨.point,eq.symm ▸ Typed.add l h Family.closedAdd⟩
  | .array (x :: xs) =>
    let cells ← cells? r b (x :: xs)
    return ⟨.vector,eq.symm ▸ Typed.vector (by simp) cells.down⟩
  | _ => atom? r b e

inductive Extra where
  | element | array
  deriving DecidableEq, Repr

def Extra.shape (c : Bool) : Extra → OutputShape.Shape
  | .element => .elem c | .array => .array c

def Extra.dest (f : Family) : Extra → ScalarType
  | .element => f.subtype | .array => .array f.subtype

def extra? (c : Bool) : OutputShape.Shape → Option Extra
  | .elem common => if c == common then some .element else none
  | .array common => if c == common then some .array else none
  | _ => none

structure Body (r : Routine) where
  binding : NamedRangeCalls.Binding
  leading : List Extra
  trailing : List Extra
  formal : (inputArgs r).mapM (fun a => OutputShape.shape? a.type) =
    some (leading.map (Extra.shape binding.compatible) ++ binding.shape :: trailing.map (Extra.shape binding.compatible))
  term : Advanced.Expr
  alias : Option Name
  source : OutputShape.selects? r = some [.expression term alias]
  result : Role
  declared : (OutputShape.outputTypes r).mapM (NamedRangeCalls.declared? binding.compatible) = some [result]
  typed : Typed r binding term result

def Body.extras (p : Body r) := p.leading ++ p.trailing

def body? (r : Routine) : Option (Body r) := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && polyResultDeducible r && agreesWithOutputs r &&
    r.arguments.all (fun a => a.mode != .variadic && a.name.all exactIdentifier) && exactIdentifier r.name &&
    (inputArgs r).length ≤ 100 && (outputArgs r).isEmpty && (r.result matches .scalar _))
  let shapes ← (inputArgs r).mapM (fun a => OutputShape.shape? a.type)
  let i := shapes.findIdx fun s => s matches .range _ | .multi _
  let s :: rest := shapes.drop i | none
  let b ← match s with
    | .range c => pure (NamedRangeCalls.Binding.mk c false)
    | .multi c => pure (NamedRangeCalls.Binding.mk c true)
    | _ => none
  let leading ← (shapes.take i).mapM (extra? b.compatible)
  let tail ← rest.mapM (extra? b.compatible)
  if formal : (inputArgs r).mapM (fun a => OutputShape.shape? a.type) =
      some (leading.map (Extra.shape b.compatible) ++ b.shape :: tail.map (Extra.shape b.compatible)) then
    match source : OutputShape.selects? r with
    | some [.expression e alias] =>
      let t ← infer? r b e
      if declared : (OutputShape.outputTypes r).mapM (NamedRangeCalls.declared? b.compatible) = some [t.val] then
        return ⟨b,leading,tail,formal,e,alias,source,t.val,declared,t.property⟩
      none
    | _ => none
  else none

/-- Small decimal tokens permit exact comparison before conversion to
float8. Distinct endpoints have separation at least 10^-6 and magnitude
at most 10^8. This is larger than one binary64 ulp throughout the domain.
A sign on a decimal token is included in the comparison. -/
structure Number where
  numerator : Int
  denominator : Nat
  type : ScalarType
  size : numerator.natAbs ≤ 100000000
  precision : 0 < denominator ∧ denominator ≤ 1000

def number? (e : Advanced.Expr) : Option Number := do
  let (n,d) ← NamedArguments.Literal.numeric? e
  if h : n.natAbs ≤ 100000000 ∧ 0 < d ∧ d ≤ 1000 then
    return ⟨n,d,if (NamedArguments.Literal.signed? e).isSome then .int32 else .numeric [],h.1,h.2⟩
  else none

/-- With positive denominators the scaled values preserve the ordering
of the original rationals. Two unequal inputs cannot collapse within
10^-6 of each other. -/
theorem separation (x y : Number)
    (gt : x.numerator * y.denominator > y.numerator * x.denominator) :
    (1 : Int) * (x.denominator * y.denominator : Nat) ≤
      (x.numerator * y.denominator - y.numerator * x.denominator) * 1000000 := by
  have bound := Nat.mul_le_mul x.precision.2 y.precision.2
  omega

/-- Additional closed arguments may use explicit scalar casts. Restrict
integer casts to signed integers within the target domain. -/
def scalar? (e : Advanced.Expr) : Option ScalarType := do
  match e with
  | .literal (.bool _) => return .bool
  | .cast x ty =>
    let n ← number? x
    let t ← match ty with
      | ⟨.real,[]⟩ => pure ScalarType.real
      | ⟨.doublePrecision,[]⟩ => pure ScalarType.doublePrecision
      | ⟨.smallInt,[]⟩ => pure ScalarType.smallInt
      | ⟨.int,[]⟩ => pure ScalarType.int32
      | ⟨.bigInt,[]⟩ => pure ScalarType.int64
      | ⟨.numeric,[]⟩ => pure (ScalarType.numeric [])
      | _ => none
    if [ScalarType.smallInt,.int32,.int64].contains t then
      guard (n.type == .int32 && NamedArguments.Literal.fits n.numerator t)
    return t
  | _ => return (← number? e).type

def actual? (e : Advanced.Expr) : Option ScalarType := do
  match e with
  | .array (x :: xs) =>
    let t ← scalar? x
    guard ((← xs.mapM scalar?).all (· == t))
    return .array t
  | _ => scalar? e

inductive Endpoint where
  | unbounded | number (v : Number) | boolean

def endpoint? : Advanced.Expr → Option Endpoint
  | .null => some .unbounded
  | .literal (.bool _) => some .boolean
  | e => (number? e).map .number

def Endpoint.accepts (f : Family) : Endpoint → Bool
  | .unbounded => true
  | .number n => implicitCast n.type f.subtype
  | .boolean => false

def descending : Endpoint → Endpoint → Bool
  | .number x,.number y => x.numerator * (y.denominator : Int) > y.numerator * (x.denominator : Int)
  | _,_ => false

structure Constructor where
  family : Family
  lo : Endpoint
  hi : Endpoint
  flags : NamedRangeCalls.Bound

def constructor? (f : Installed) (packed : Bool) (e : Advanced.Expr) : Option Constructor := do
  let x ← if packed then do
      let .call path [arg] := e | none
      guard (builtinName path == some "multirange")
      pure arg
    else pure e
  let .call path args := x | none
  let kind ← family? f path
  match args with
  | [l,u] => return ⟨kind,← endpoint? l,← endpoint? u,.word "[)"⟩
  | [l,u,g] => return ⟨kind,← endpoint? l,← endpoint? u,← NamedRangeCalls.bound? g⟩
  | _ => none

/-- Resolve the nested constructor signature during analysis, before
entering either it or the SQL function. -/
def Constructor.matches (x : Constructor) : Bool :=
  Endpoint.accepts x.family x.lo && Endpoint.accepts x.family x.hi &&
    decide (NamedRangeCalls.flags x.flags ≠ some .signature)

def Constructor.issue (x : Constructor) : Option NamedRangeCalls.Failure :=
  NamedRangeCalls.flags x.flags <|> if descending x.lo x.hi then some .order else none

theorem Constructor.ordered (x : Constructor) (ok : x.issue = none) :
    NamedRangeCalls.flags x.flags = none ∧ descending x.lo x.hi = false := by
  cases ff : NamedRangeCalls.flags x.flags <;> cases rev : descending x.lo x.hi <;>
    simp [issue,ff,rev] at *

/-- Simple families require identity. In a compatible family, implicit
argument coercion is allowed, but the range's subtype cannot change. -/
def admits (common : Bool) (src dst : ScalarType) : Bool :=
  if common then implicitCast src dst else src == dst

inductive Assign (common : Bool) (f : Family) : List ScalarType → List Extra → Prop where
  | nil : Assign common f [] []
  | cons (coercion : admits common t (Extra.dest f a) = true)
      (tail : Assign common f ts as') : Assign common f (t :: ts) (a :: as')

def assign (common : Bool) (f : Family) : List ScalarType → List Extra → Bool
  | [],[] => true
  | t :: ts,a :: as' => admits common t (Extra.dest f a) && assign common f ts as'
  | _,_ => false

theorem assign_iff : assign c f ts es = true ↔ Assign c f ts es := by
  induction ts generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => exact ⟨fun h => by contradiction,fun h => by cases h⟩
  | cons t ts ih =>
    cases es with
    | nil => exact ⟨fun h => by contradiction,fun h => by cases h⟩
    | cons a es =>
      simp only [assign,Bool.and_eq_true,ih]
      exact ⟨fun ⟨h,k⟩ => .cons h k,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

theorem Assign.position {i : Nat} (a : Assign c f ts es) (arg : ts[i]? = some t) :
    ∃ formal, es[i]? = some formal ∧ admits c t (Extra.dest f formal) = true := by
  induction a generalizing i with
  | nil => simp at arg
  | cons h _ ih =>
    cases i with
    | zero => simp at arg; subst t; exact ⟨_,rfl,h⟩
    | succ i => simpa using ih (i := i) arg

structure Call where
  label : Name
  range : Constructor
  actuals : List ScalarType

def call? (p : Body r) (f : Installed) (item : Advanced.SelectItem) : Option Call := do
  let .expression (.call path args) a := item | none
  let first :: tail := args.drop p.leading.length | none
  let label := a.getD r.name
  guard ((path == [r.name] || path == ["public",r.name]) && exactIdentifier label &&
    tail.length == p.trailing.length)
  return ⟨label,← constructor? f p.binding.packed first,← (args.take p.leading.length ++ tail).mapM actual?⟩

structure Slot (p : Body r) (f : Installed) where
  item : Advanced.SelectItem
  call : Call
  linked : call? p f item = some call

def slots? (p : Body r) (f : Installed) : (items : List Advanced.SelectItem) →
    Option {xs : List (Slot p f) // xs.map (·.item) = items}
  | [] => some ⟨[],rfl⟩
  | x :: xs => do
    match h : call? p f x with
    | some v =>
      let more ← slots? p f xs
      return ⟨⟨x,v,h⟩ :: more.val,by simp [more.property]⟩
    | none => none

variable {p : Body r} {f : Installed}

def Slot.bound (s : Slot p f) : Bool :=
  s.call.range.matches && assign p.binding.compatible s.call.range.family s.call.actuals p.extras

def Slot.Bound (s : Slot p f) : Prop :=
  s.call.range.matches = true ∧ Assign p.binding.compatible s.call.range.family s.call.actuals p.extras

theorem Slot.bound_iff (s : Slot p f) : s.bound = true ↔ s.Bound := by
  simp only [bound,Bound,Bool.and_eq_true,assign_iff]

def Slot.column (s : Slot p f) : List String := [s.call.label,s.call.range.family.label p.result]

def Slot.report (s : Slot p f) : Json :=
  let family := s.call.range.family
  let label := fun (a : Extra) => family.label (if a == .array then .vector else .point)
  Json.mkObj [("column",toJson s.call.label),("range",toJson (family.label .span)),
    ("multirange",toJson (family.label .multi)),("subtype",toJson (family.label .point)),
    ("bound",toJson s.bound),("parameterTypes",toJson (p.leading.map label ++ family.label p.binding.role ::
      p.trailing.map label))]

inductive Decision (xs : List (Slot p f)) where
  | signature (no : ¬ ∀ s ∈ xs, s.Bound)
  | constructorError (bound : ∀ s ∈ xs, s.Bound) (err : NamedRangeCalls.Failure)
      (only : xs.filterMap (·.call.range.issue) = [err])
  | accepted (bound : ∀ s ∈ xs, s.Bound) (ok : ∀ s ∈ xs, s.call.range.issue = none)

variable {xs : List (Slot p f)}

/-- Argument resolution for the entire list precedes constructor
execution. Multiple constructor failures could be visited in a different
order and do not determine a diagnostic in this rule. -/
def decide? (xs : List (Slot p f)) : Option (Decision xs) := do
  have iff : xs.all Slot.bound = true ↔ ∀ s ∈ xs, s.Bound := by
    simp only [List.all_eq_true,Slot.bound_iff]
  if h : xs.all Slot.bound = true then
    match issues : xs.filterMap (·.call.range.issue) with
    | [] => return .accepted (iff.mp h) (by simpa using issues)
    | [failure] => return .constructorError (iff.mp h) failure issues
    | _ => none
  else return .signature (mt iff.mpr h)

def Decision.issue : Decision xs → Option NamedRangeCalls.Failure
  | .signature .. => some .signature
  | .constructorError _ err _ => some err
  | .accepted .. => none

theorem Decision.success_iff (d : Decision xs) : d.issue = none ↔
    (∀ s ∈ xs, s.Bound) ∧ ∀ s ∈ xs, s.call.range.issue = none := by
  cases d with
  | signature h => simp [issue,h]
  | accepted bound ok => exact ⟨fun _ => ⟨bound,ok⟩,fun _ => rfl⟩
  | constructorError _ err only =>
    have no : ¬ ∀ s ∈ xs, s.call.range.issue = none := by
      intro yes
      have empty : xs.filterMap (·.call.range.issue) = [] := by simpa using yes
      simp [empty] at only
    simp [issue,no]

/-- Even a constructor error in a different target cannot take
precedence over an incompatible actual at a known formal position.
Indices here skip the range slot, whose OID fixes the family. -/
theorem Decision.incompatible (d : Decision xs) {s : Slot p f} (atSlot : s ∈ xs)
    {i : Nat} (actual : s.call.actuals[i]? = some t) (formal : p.extras[i]? = some e)
    (refused : admits p.binding.compatible t (Extra.dest s.call.range.family e) = false) :
    d.issue = some .signature := by
  have impossible : ¬ ∀ x ∈ xs, x.Bound := by
    intro bound
    obtain ⟨other,h,cast⟩ := (bound s atSlot).2.position actual
    rw [formal] at h
    cases h
    simp [refused] at cast
  cases d with
  | signature _ => rfl
  | constructorError bound _ _ | accepted bound _ => contradiction

theorem Decision.unique (x y : Decision xs) : x.issue = y.issue := by
  by_cases h : x.issue = none
  · exact h.trans ((y.success_iff.mpr (x.success_iff.mp h)).symm)
  have k : y.issue ≠ none := fun ok => h (x.success_iff.mpr (y.success_iff.mp ok))
  cases x <;> cases y <;> simp [issue] at * <;> grind

def query? (tree : Advanced.Statement) : Option (List Advanced.SelectItem) := do
  let .query q := tree | none
  let .select s := q.body | none
  guard (q == { body := .select {items := s.items} } && !s.items.isEmpty && s.items.length ≤ 1664)
  return s.items

structure Checked (r : Routine) (doc : Json) (source : String) where
  registry : SearchPath.Installation r doc
  ddl : String
  supplied : doc.getObjValAs? String "routineRangeType" = .ok ddl
  installed : Installed
  created : installed? ddl = some installed
  raw : PostgresGrammar.Parsed source
  errors : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none
  tree : Advanced.Statement
  parsed : Advanced.parse source = .ok tree
  items : List Advanced.SelectItem
  list : query? tree = some items
  body : Body r
  slots : List (Slot body installed)
  linked : slots.map (·.item) = items
  decision : Decision slots

def check? (r : Routine) (doc : Json) (source : String) : Option (Checked r doc source) := do
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  let registry ← SearchPath.installation? r doc
  match supplied : doc.getObjValAs? String "routineRangeType" with
  | .ok ddl =>
    guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg),
      ("routineNamedCall",toJson source),("routineRangeType",toJson ddl)])
    let raw ← (PostgresGrammar.parse source).toOption
    if errors : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none then
      match created : installed? ddl, parsed : Advanced.parse source with
      | some f,.ok tree =>
        guard (![f.name,f.multi,"_" ++ f.name,"_" ++ f.multi].contains r.name)
        match list : query? tree with
        | some items =>
          let body ← body? r
          let slots ← slots? body f items
          return ⟨registry,ddl,supplied,f,created,raw,errors,tree,parsed,items,list,body,slots.val,
              slots.property,← decide? slots.val⟩
        | none => none
      | _,_ => none
    else none
  | .error _ => none

/-- Each original target has a checked constructor, parameter coercions
and a specialized column at that exact output position. -/
theorem Checked.position (x : Checked r doc source) (ok : x.decision.issue = none)
    {i : Nat} {item : Advanced.SelectItem} (atItem : x.items[i]? = some item) :
    ∃ c, call? x.body x.installed item = some c ∧
      Assign x.body.binding.compatible c.range.family c.actuals x.body.extras ∧
      c.range.matches = true ∧ NamedRangeCalls.flags c.range.flags = none ∧
      descending c.range.lo c.range.hi = false ∧
      (x.slots.map Slot.column)[i]? = some [c.label,c.range.family.label x.body.result] := by
  rw [← x.linked,List.getElem?_map] at atItem
  obtain ⟨slot,found,eq⟩ := Option.map_eq_some_iff.mp atItem
  subst item
  have mem := List.mem_of_getElem? found
  obtain ⟨bound,clear⟩ := x.decision.success_iff.mp ok
  obtain ⟨ctor,args⟩ := bound slot mem
  obtain ⟨flags,order⟩ := slot.call.range.ordered (clear slot mem)
  exact ⟨slot.call,slot.linked,args,ctor,flags,order,by simp [found,Slot.column]⟩

/-- Every actual paired with a scalar or array formal is converted to
that argument's own family. A mismatch in one slot cannot be repaired by
using the subtype determined by a neighboring call. -/
theorem Checked.argument (x : Checked r doc source) (ok : x.decision.issue = none)
    {i j : Nat} (atItem : x.items[i]? = some item) (read : call? x.body x.installed item = some c)
    (actual : c.actuals[j]? = some t) (formal : x.body.extras[j]? = some e) :
    admits x.body.binding.compatible t (Extra.dest c.range.family e) = true := by
  obtain ⟨other,h,assigned,_⟩ := x.position ok atItem
  rw [read] at h
  cases h
  obtain ⟨arg,found,cast⟩ := assigned.position actual
  rw [formal] at found
  cases found
  exact cast

def Checked.report (x : Checked r doc source) : Json :=
  Json.mkObj ([("schema",toJson "public"),("name",toJson r.name),
    ("installedRange",toJson x.installed.name),("installedMultirange",toJson x.installed.multi),
    ("subtypeDiff",toJson x.installed.diff),
    ("compatible",toJson x.body.binding.compatible),("packed",toJson x.body.binding.packed),
    ("targets",toJson (x.slots.map Slot.report))] ++
    match x.decision.issue with
    | none => [("stage",toJson "body"),("columns",toJson (x.slots.map Slot.column))]
    | some err => [("stage",toJson (if err == .signature then "argument-lookup" else err.stage)),
        ("sqlstate",toJson err.code)])

def conditions := [
  "The public range declaration and its constructors are installed alongside the one registered SQL function. The stock pg_catalog precedes public, with no other objects affecting lookup, casts, operators or types.",
  "PostgreSQL 16.15 with UTF8, stock numeric conversions and binary64 rounding, sufficient privileges and resources. No extra hooks, temporary objects or concurrent catalog changes. The report concerns type resolution and constructor failures, not result values."]

end SQLean.RoutineContract.NumericRangeCalls
