import SQLean.PostgresScript
import SQLean.RoutineContract.PolymorphicFamily
import SQLean.InitialCatalog.Query
import SQLean.PLpgSQL.EntryFlow
import SQLean.PLpgSQL.CommandBinding

/-!
Consequences of SQL and PL/pgSQL bodies under separately stated invocation
premises. The caller still owns overload selection, variadic packing, and
the existence of a registered function. A proof about a body cannot install
a function in a missing schema.
-/
namespace SQLean.RoutineContract.Invocation
open Advanced SelectContract
open Lean (Json toJson)
open OutputShape (Binding Typed inputShape)

private abbrev E := Advanced.Expr
private def par (n : Nat) : E := .parameter (.numbered n)
private def column (n : Name) : E := .column none n none
private def single (e : E) (source : Option Advanced.From := none) : Advanced.Query :=
  {body := .select {items := [.expression e none],source}}
private def any (n : Name) : DataType := ⟨.named none n,[]⟩
private def input (t : DataType) : RoutineArgument := ⟨none,t,.input⟩

/-! A generated subscript stream and a single MAX aggregate. -/
namespace Packed

inductive Seed where
  | atOne
  | leading
  deriving DecidableEq

def Seed.slot : Seed → Nat | .atOne => 1 | .leading => 2
def Seed.args (s : Seed) : List RoutineArgument :=
  (if s == .leading then [input (any "anyelement")] else []) ++
    [⟨none,any "anyarray",.variadic⟩]

def Seed.expr : Seed → E
  | .atOne => .subscript (par 1) [.index (.literal (.int 1))]
  | .leading => par 1

def Seed.term (s : Seed) (idx : Name) : E :=
  .greatest [s.expr,.aggregate .max (.subscript (par s.slot) [.index (column idx)]) false]

def Seed.query (s : Seed) (rel idx : Name) (reverse : Bool) : Advanced.Query :=
  let call : E := .call ["generate_subscripts"] [par s.slot,.literal (.int 1),.literal (.bool reverse)]
  single (s.term idx) (some (.rangeFunction call (some rel) [idx] false false))

/-- Empty and NULL arrays generate no rows. A single subscript on an
array with more than one dimension returns SQL NULL for every generated
first-dimension index. One-dimensional vectors retain their true origin. -/
inductive Input (α : Type) where
  | nullArray
  | one (value : ContainerBody.Vector α)
  | multiple (firstDimension : Nat)

def Input.atOne : Input α → Option α
  | .one v => v.index 1
  | _ => none

def Input.cells : Input α → List (Option α)
  | .nullArray => []
  | .one v => (GuardedBody.indexed v).map Prod.snd
  | .multiple n => List.replicate n none

def Input.generated (a : Input α) (reverse : Bool) :=
  if reverse then a.cells.reverse else a.cells

theorem Input.reverse_vector (v : ContainerBody.Vector α) :
    (Input.one v).generated true = v.cells.reverse := by
  simp [generated,cells,GuardedBody.indexed_values]

/-- The bound order is total and agrees with the stock aggregate. Where
an ordering equates distinct representations, require invariance under
swapping adjacent candidates, or compare in the quotient by tied values. -/
structure Order (α : Type) where
  less : α → α → Bool
  swap : ∀ x a b, GuardedBody.extremum less true (GuardedBody.extremum less true x a) b =
    GuardedBody.extremum less true (GuardedBody.extremum less true x b) a

def maximum (o : Order α) (xs : List (Option α)) : Option α :=
  xs.foldl (GuardedBody.extremum o.less true) none

theorem maximum_permutation (o : Order α) {xs ys : List (Option α)} (h : xs.Perm ys) :
    maximum o xs = maximum o ys := by
  suffices ∀ x, xs.foldl (GuardedBody.extremum o.less true) x =
      ys.foldl (GuardedBody.extremum o.less true) x from this none
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ ih => exact fun _ => ih _
  | swap x y _ => intro a; simp only [List.foldl_cons]; rw [o.swap a y x]
  | trans _ _ ih ih' => exact fun a => (ih a).trans (ih' a)

theorem maximum_null (o : Order α) (xs : List (Option α)) :
    maximum o xs = none ↔ ∀ x ∈ xs, x = none := by
  have rev : GuardedBody.extremum o.less true =
      GuardedBody.extremum (fun x y => o.less y x) false := by
    funext x y
    cases x <;> cases y <;> rfl
  unfold maximum
  rw [rev]
  exact GuardedBody.minimum_present _ _

theorem maximum_attained (o : Order α) {xs : List (Option α)} {x : α}
    (selected : maximum o xs = some x) : some x ∈ xs := by
  have step (a b : Option α) :
      GuardedBody.extremum o.less true a b = a ∨ GuardedBody.extremum o.less true a b = b := by
    cases a <;> cases b <;> simp [GuardedBody.extremum]
    rename_i y z
    cases o.less y z <;> simp
  have loop (ys : List (Option α)) (a : Option α) :
      ys.foldl (GuardedBody.extremum o.less true) a = some x → some x ∈ a :: ys := by
    induction ys generalizing a with
    | nil => simp; exact Eq.symm
    | cons b ys ih =>
      intro eq
      rcases List.mem_cons.mp (ih _ eq) with hit | later
      · rcases step a b with h | h <;> simp [hit,h]
      · simp [later]
  simpa using loop xs none selected

/-- Adding an existing non-null candidate cannot change the selected
value. The swapping law lets us move its copy next to the original. -/
theorem maximum_dominates (o : Order α) {xs : List (Option α)} {x : α} (member : some x ∈ xs) :
    GuardedBody.extremum o.less true (maximum o xs) (some x) = maximum o xs := by
  let f := GuardedBody.extremum o.less true
  have twice (a : Option α) : f (f a (some x)) (some x) = f a (some x) := by
    cases a with
    | none => simp [f,GuardedBody.extremum]
    | some y =>
      cases h : o.less y x <;> simp [f,GuardedBody.extremum,h]
  have commute (ys : List (Option α)) (a : Option α) :
      f (ys.foldl f a) (some x) = ys.foldl f (f a (some x)) := by
    induction ys generalizing a with
    | nil => rfl
    | cons b ys ih => rw [List.foldl_cons,List.foldl_cons,ih]; exact congrArg (ys.foldl f) (o.swap a b (some x))
  have loop (ys : List (Option α)) (a : Option α) (h : some x ∈ ys) :
      f (ys.foldl f a) (some x) = ys.foldl f a := by
    induction ys generalizing a with
    | nil => simp at h
    | cons b ys ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with h | h
      · subst b
        rw [commute,twice]
      · exact ih _ h
  exact loop xs none member

def run (o : Order α) (s : Seed) (reverse : Bool) (a : Input α) (leading : Option α) : Option α :=
  GuardedBody.extremum o.less true (if s == .leading then leading else a.atOne)
    (maximum o (a.generated reverse))

theorem run_all_candidates (o : Order α) (s : Seed) (reverse : Bool) (a : Input α)
    (leading : Option α) :
    run o s reverse a leading =
      maximum o (a.generated reverse ++ [if s == .leading then leading else a.atOne]) := by
  unfold run maximum
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact o.swap none _ _

theorem run_reverse (o : Order α) (s : Seed) (a : Input α) (leading : Option α) :
    run o s true a leading = run o s false a leading := by
  simp [run,Input.generated,maximum_permutation o (List.reverse_perm _)]

theorem run_empty (o : Order α) (b : Bool) (x : Option α) :
    run o .leading b .nullArray x = x ∧ run o .atOne b .nullArray x = none := by
  cases b <;> cases x <;> exact ⟨rfl,rfl⟩

/-- A homogeneous aggregate and a compatible ordering are both needed.
Membership in a polymorphic family alone supplies neither condition. -/
def Supports (t : ScalarType) : Prop :=
  aggregateSignature .max t = some t ∧ OutputShape.Guarded.Ordered t

inductive Term (v : Binding r) (idx : Name) : E → ScalarType → Prop where
  | greatestMax (left : Typed v x t) (array : Typed v a (.array t)) (supported : Supports t) :
    Term v idx (.greatest [x,.aggregate .max (.subscript a [.index (column idx)]) false]) t

structure Certificate (r : Routine) where
  seed : Seed
  rel : Name
  idx : Name
  reverse : Bool
  signature : (r.arguments == seed.args && r.result == .scalar (any "anyelement")) = true
  selected : (r.body == .quoted [.query (seed.query rel idx reverse)]) = true
  array : inputShape r (par seed.slot) = some (.array false)
  seedType : ∀ v : Binding r, Typed v seed.expr (v.element false)

theorem Certificate.typed {r} (w : Certificate r) (v : Binding r) (ok : Supports (v.element false)) :
    Term v w.idx (w.seed.term w.idx) (v.element false) :=
  .greatestMax (w.seedType v) (.read w.array) ok

private def seedType? (r : Routine) : (s : Seed) →
    Option (PLift (∀ v : Binding r, Typed v s.expr (v.element false)))
  | .atOne => do
    if slot : inputShape r (par 1) = some (.array false) then
      return ⟨fun v => Typed.index (v := v) (n := 1) (.read slot) (by decide)⟩
    none
  | .leading => do
    if slot : inputShape r (par 1) = some (.elem false) then return ⟨fun v => Typed.read (v := v) slot⟩
    none

def certify? (r : Routine) : Option (Certificate r) := do
  let .quoted [.query q] := r.body | none
  let .select stmt := q.body | none
  let some (.rangeFunction (.call _ [_,_,.literal (.bool rev)]) (some rel) [idx] false false) :=
    stmt.source | none
  guard (r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.properties.isEmpty && TableNamespace.idOK rel && TableNamespace.idOK idx)
  let s := if r.arguments.length == 1 then Seed.atOne else Seed.leading
  if sig : r.arguments == s.args && r.result == .scalar (any "anyelement") then
    if q : r.body == .quoted [.query (s.query rel idx rev)] then
      if a : inputShape r (par s.slot) = some (.array false) then
        let ⟨h⟩ ← seedType? r s
        return ⟨s,rel,idx,rev,sig,q,a,h⟩
  none

/-- The ordinary polymorphic checker still records coverage for its own
profile. This independent matrix concerns MAX and GREATEST in the fixed
packed program. For two excluded types the native gate verifies the
absence of an applicable stock overload, including implicit coercions. -/
inductive Unavailable : ScalarType → Prop where
  | boolean : Unavailable .bool
  | json : Unavailable .json

variable {r : Routine}

inductive Decision (p : Certificate r) (t : ScalarType) : Option String → Prop where
  | valid (operators : Supports t)
      (typed : ∀ v : Binding r, v.element false = t → Term v p.idx (p.seed.term p.idx) t) :
      Decision p t none
  | missing (outside : Unavailable t) (absent : aggregateSignature .max t = none) :
      Decision p t (some "42883")

private def inputs (s : Seed) (t : ScalarType) : List ScalarType :=
  if s == .atOne then [.array t] else [t,.array t]

structure Checked (p : Certificate r) (v : PolymorphicFamily.Invocation) where
  element : ScalarType
  arguments : v.types = inputs p.seed element
  concrete : Routine
  bound : invocationRoutine r (some v.types) (arrayPolymorphic r) = .ok concrete
  failure : Option String
  decision : Decision p element failure

private def decision? (p : Certificate r) (t : ScalarType) : Option {code // Decision p t code} := do
  if m : aggregateSignature .max t = some t then
    if g : extremumSignature [.known ⟨t,true⟩,.known ⟨t,true⟩] = some ⟨t,true⟩ then
      let operators : Supports t := ⟨m,g⟩
      return ⟨none,.valid operators (fun v e => e ▸ p.typed v (e.symm ▸ operators))⟩
  if h : t = .bool then
    return ⟨some "42883",.missing (by rw [h]; exact .boolean) (by rw [h]; rfl)⟩
  if h : t = .json then
    return ⟨some "42883",.missing (by rw [h]; exact .json) (by rw [h]; rfl)⟩
  none

private def checkCall? (p : Certificate r) (v : PolymorphicFamily.Invocation) : Option (Checked p v) := do
  let some (.array t) := v.types.getLast? | none
  if args : v.types = inputs p.seed t then
    match bound : invocationRoutine r (some v.types) (arrayPolymorphic r) with
    | .ok concrete =>
      let ⟨failure,result⟩ ← decision? p t
      return ⟨t,args,concrete,bound,failure,result⟩
    | _ => none
  none

inductive Checks (p : Certificate r) : List PolymorphicFamily.Invocation → Type where
  | nil : Checks p []
  | cons (first : Checked p call) (rest : Checks p calls) : Checks p (call :: calls)

private def checkAll? (p : Certificate r) : (vs : List PolymorphicFamily.Invocation) → Option (Checks p vs)
  | [] => some .nil
  | v :: vs => return .cons (← checkCall? p v) (← checkAll? p vs)

private def elementLabel : ScalarType → String
  | .int32 => "integer"
  | .int64 => "bigint"
  | .bool => "boolean"
  | t => typeNameLabel t.dataType.name

def Checks.describe {p : Certificate r} : {vs : List PolymorphicFamily.Invocation} → Checks p vs → List Json
  | _, .nil => []
  | _, .cons c rest =>
    Json.mkObj [("element",toJson (elementLabel c.element)),("sqlstate",toJson c.failure)] :: rest.describe

private def matrix? (p : Certificate r) : Option (List Json) := do
  let vs ← PolymorphicFamily.vectors r .broad
  let all ← checkAll? p vs
  return all.describe

def report? (r : Routine) : Option Json := do
  let w ← certify? r
  return Json.mkObj [("rule","greatest-max"),("stage","conditional-sql-body"),
    ("stockBindings",toJson (← matrix? w)),("arrayPosition",toJson w.seed.slot),("seed",if w.seed == .leading then "argument-1" else "subscript-1"),
    ("reverse",toJson w.reverse),("index",toJson w.idx),
    ("scope","On entry with a legal packed variadic array, matching scalar type, stock MAX at that element type and a compatible total ordering for GREATEST. Assume successful operations and invariance under reordering tied values. Empty or NULL arrays yield no indices. One subscript on a multidimensional array yields NULL.")]

end Packed

/-! Default substitution is separate from SQL NULL. An omitted text
default binds anyelement to text, so this branch uses the identity cast.
An explicitly supplied non-null argument uses its own resolved text cast. -/
namespace TextDefault

inductive Actual (α : Type) where
  | omitted
  | supplied (value : Option α)

def run (fallback : String) (cast : α → String) : Actual α → Option String
  | .omitted => some fallback
  | .supplied x => x.map cast

theorem omitted (s : String) (cast : α → String) : run s cast .omitted = some s := rfl
theorem explicit_null (s : String) (cast : α → String) : run s cast (.supplied none) = none := rfl
theorem provided (s : String) (cast : α → String) (x : α) :
    run s cast (.supplied (some x)) = some (cast x) := rfl

private def asText (e : E) : E := .cast e ⟨.text,[]⟩

structure Certificate (r : Routine) where
  fallback : String
  source : (r.defaults == [(0,asText (.literal (.text fallback)))]) = true
  body : (r.body == .quoted [.query (single (asText (par 1)))]) = true
  slot : inputShape r (par 1) = some (.elem false)
  result : OutputShape.Witness r

theorem Certificate.typed {r} (p : Certificate r) (v : Binding r) :
    Typed v (asText (.literal (.text p.fallback))) .text ∧ Typed v (asText (par 1)) .text :=
  ⟨.text,.asText (b := false) (.read p.slot)⟩

def certify? (r : Routine) : Option (Certificate r) := do
  let [(0,.cast (.literal (.text s)) _)] := r.defaults | none
  guard (r.properties.isEmpty && r.arguments == [input (any "anyelement")] &&
    r.result == .scalar ⟨.text,[]⟩)
  if src : r.defaults == [(0,asText (.literal (.text s)))] then
    if same : r.body == .quoted [.query (single (asText (par 1)))] then
      if slot : inputShape r (par 1) = some (.elem false) then
        return ⟨s,src,same,slot,← OutputShape.certify r⟩
  none

def report? (r : Routine) : Option Json := do
  let c ← certify? r
  return Json.mkObj [("rule","text-default"),("stage","conditional-sql-body"),
    ("omitted",toJson c.fallback),("explicitNull",Json.null),("resultOid",toJson 25),
    ("scope","After legal argument binding, an omitted argument selects the text default. A supplied argument uses its successful strict cast to text. An explicit SQL NULL stays NULL.")]

end TextDefault

/-! The SQL validator performs raw parsing for polymorphic arguments.
Unbound tables are resolved only when the stored statement is analyzed. -/
namespace MissingRange

structure Certificate (r : Routine) where
  query : Advanced.Query
  name : Name
  source : r.body = .quoted [.query query]
  absent : InitialCatalog.QueryLookup.refute? query = some (.noRelation name)

def certify? (r : Routine) : Option (Certificate r) := do
  guard (r.arguments == [input (any "anyelement")] && r.result == .scalar (any "anyelement") &&
    r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  match h : r.body with
  | .quoted [.query q] =>
    let .select s := q.body | none
    let [.expression (.column none col none) none] := s.items | none
    let some (.table rel none [] none) := s.source | none
    guard (TableNamespace.idOK rel && TableNamespace.idOK col &&
      q == single (column col) (some (.table rel)))
    match lookup : InitialCatalog.QueryLookup.refute? q with
    | some (.noRelation n) => return ⟨q,n,h,lookup⟩
    | _ => none
  | _ => none

def report? (r : Routine) : Option Json := do
  let proof ← certify? r
  return Json.mkObj [("rule","missing-range"),("stage","first-use"),("sqlstate","42P01"),
    ("relation",toJson proof.name),
    ("scope","After legal binding and entry in the same fresh PostgreSQL 16.15 catalog, with no new relations or search path changes. FROM resolution precedes checking the selected column and assigning the result.")]

end MissingRange

/-- An unavailable creation namespace prevents an invocation. The
substitution and value proofs can still be checked against the same AST
independently of registration. Preserve the original creation failure. -/
private def blocked? (r : Routine) : Option Json := do
  let ns ← r.schema
  guard (InitialCatalog.unknownSchema ns)
  let family ← PolymorphicFamily.report? r
  let symbolic ← (family.getObjVal? "symbolicBody").toOption
  let shape ← (family.getObjVal? "outputShape").toOption
  guard (symbolic != Json.null && shape != Json.null)
  return Json.mkObj [("rule","unavailable-schema"),("stage","conditional-sql-body"),
    ("schema",toJson ns),("symbolicBody",symbolic),("outputShape",shape),
    ("scope","Independent of registration. If the declaration is installed in its stated schema under the stock search path and the caller supplies a legal substitution, the symbolic derivation applies under its output guard.")]

def supplement? (r : Routine) (registered : Bool) (failure : Option String) : Option Json := do
  if registered then return ← Packed.report? r <|> TextDefault.report? r <|> MissingRange.report? r
  guard (failure == some "postgresql.3F000")
  blocked? r

/-! PL/pgSQL local initialization precedes entry into this block's own
exception handler. The fresh and supplied environments remain separate. -/
namespace Temporary

private def textType : DataType := ⟨.text,[]⟩
private def jsonType : DataType := ⟨.jsonb,[]⟩
private def call (n : Name) : E := .call ["pg_temp",n] []

structure Initializer where
  parameter : Name
  localName : Name
  helper : Name

private def declaration (x : Initializer) : PLDeclaration :=
  .scalar ⟨x.localName,jsonType,false,false,some (call x.helper)⟩

def initializer? (r : Routine) : Option Initializer := do
  let .plpgsql (.handled [decl] _ _ .done) := r.body | none
  let .scalar ⟨name,_,_,_,some (.call ["pg_temp",callee] [])⟩ := decl | none
  let [⟨some arg,_,_⟩] := r.arguments | none
  let p := Initializer.mk arg name callee
  guard (r.schema == some "pg_temp" && !r.replace && r.arguments == [⟨some arg,textType,.input⟩] &&
    r.result == .scalar textType && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.properties.isEmpty && r.defaults.isEmpty && decl == declaration p &&
    [r.name,callee,arg,name].all TableNamespace.idOK && arg != name &&
    ![arg,name].any (["found","sqlstate","sqlerrm","pg_temp"].contains))
  return p

/-- A failed declaration initializer precedes both the dynamic command
and this block’s handlers. The success branch here models only a command
that completes and a second successful image lookup. -/
def enter (first : Option (Option Unit)) (readAgain : Unit → Option Unit) : Except String String :=
  match first with
  | none => .error "42883"
  | some image =>
    if GuardedBody.distinct (· == ·) image (readAgain ()) then .ok "changed"
    else .ok "00000"

theorem before_command (next : Unit → Option Unit) : enter none next = .error "42883" := rfl

theorem null_images :
    enter (some none) (fun _ => none) = .ok "00000" := rfl

structure Missing (r : Routine) where
  first : Initializer
  entered : initializer? r = some first
  absent : first.helper ∉ [r.name]
  failure : ∀ next, enter none next = .error "42883"

def missing? (r : Routine) : Option (Missing r) := do
  match h : initializer? r with
  | some p =>
    if absent : p.helper ∉ [r.name] then return ⟨p,h,absent,before_command⟩
    none
  | none => none

def Missing.outcome {r} (x : Missing r) : PLpgSQL.EntryFlow.Outcome :=
  ⟨"first-use","temporary-initializer",
   "After registration, call the pg_temp function with a text argument. Its temporary namespace contains only that routine. The default expression runs before EXECUTE and before entering its own exception handler. No preceding statement is applied.",
   some ⟨"postgresql.42883","Missing temporary initializer pg_temp." ++ x.first.helper ++ "()"⟩,
   [("missingRoutine",toJson x.first.helper),("localTypeOid",toJson 3802),("executeReached",toJson false)]⟩

private def program (p : Initializer) : PLProgram :=
  let ret (s : String) : PLProgram := .returnValue (.literal (.text s)) .done
  let handlers : PLHandlers := .more [.sqlstate "ZX001"] (ret "00000")
    (.last [.others] (.returnValue (column "sqlstate") .done))
  let raise : PLProgram := .raiseStructured .exception .optionsOnly
    [(.errcode,.literal (.text "ZX001"))] .done
  let test : E := .distinctFrom (call p.helper) (column p.localName) false
  let body : PLProgram := .executeSQL (.runtime (column p.parameter)) [] .discard
    (.branch test (ret "changed") .done raise)
  .handled [declaration p] body handlers .done

private def nullImage (n : Name) : Routine :=
  {name := n,schema := some "pg_temp",arguments := [],result := .scalar jsonType,
   body := .quoted [.query (single (.cast .null jsonType))]}

private def parse? (text : String) : Option Advanced.Statement := do
  guard (text.utf8ByteSize ≤ 4096 && !text.contains (Char.ofNat 0))
  let parsed ← (PostgresScript.parse text).toOption
  let [item] := parsed.statements | none
  guard item.reduction.isNone
  return item.ast

private def command? (text : String) : Option Advanced.Query := do
  let .query q ← parse? text | none
  let .select s := q.body | none
  let [.expression (.literal (.int n)) alias] := s.items | none
  guard (n < 2147483648 && alias.all TableNamespace.idOK && q == {body := .select {items := s.items}})
  return q

def snapshot (helper sql : String) : Json :=
  Json.mkObj [("tables",Json.arr #[]),("plpgsqlTemporaryRoutine",toJson helper),("plpgsqlCommandText",toJson sql)]

/-- The helper's declared SQL is a checked null JSONB projection. Both
image reads therefore return SQL NULL. The effect-free integer SELECT
has no destination. IS DISTINCT FROM is false, then the first handler
catches ZX001 after rollback of the inner subtransaction. -/
structure Supplied (r : Routine) (source : String) where
  first : Initializer
  entered : initializer? r = some first
  full : (r.body == .plpgsql (program first)) = true
  helperSql : String
  command : String
  document : Json
  decoded : Json.parse source = .ok document
  supplied : (document == snapshot helperSql command) = true
  helper : Routine
  parsed : parse? helperSql = some (.routine helper)
  definition : (helper == nullImage first.helper) = true
  certified : RoutineContract.Certificate .basicV37 [] helper {}
  query : Advanced.Query
  bound : command? command = some query
  columns : List SelectContract.OutputColumn
  valid : WithContract.BodyValid .basicV37 [] [] [] (.query query) columns []
  returned : enter (some none) (fun _ => none) = .ok "00000"

def supplied? (r : Routine) (source : String) : Option (Supplied r source) := do
  match decoded : Json.parse source with
  | .error _ => none
  | .ok doc => do
    let ddl ← (doc.getObjVal? "plpgsqlTemporaryRoutine" >>= Json.getStr?).toOption
    let sql ← (doc.getObjVal? "plpgsqlCommandText" >>= Json.getStr?).toOption
    if snap : doc == snapshot ddl sql then
      match h : initializer? r with
      | some p =>
        guard (r.name != p.helper)
        if body : r.body == .plpgsql (program p) then
          match parsed : parse? ddl with
          | some (.routine helper) =>
            if eq : helper == nullImage p.helper then
              let ⟨cert⟩ ← (RoutineContract.check .basicV37 [] helper).toOption
              match cmd : command? sql with
              | some q =>
                let checked ← (WithContract.analyze 1024 .basicV37 [] [] [] (.query q)).toOption
                if hu : checked.uses = [] then
                  return ⟨p,h,body,ddl,sql,doc,decoded,snap,helper,parsed,eq,cert,q,cmd,checked.output,hu ▸ checked.valid,null_images⟩
              | none => none
          | _ => none
      | none => none
    none

def Supplied.report {r source} (p : Supplied r source) : Json :=
  Json.mkObj [("routine",toJson p.first.helper),("resultOid",toJson 3802),("executeReached",toJson true),
    ("initial",Json.null),("after",Json.null),("distinct",toJson false),("caught","ZX001"),("returned","00000")]

def suppliedConditions :=
  ["At invocation pg_temp contains the exact SQL function declared by plpgsqlTemporaryRoutine with no competing overload. It returns SQL NULL::jsonb. The sole non-null text argument is plpgsqlCommandText. Assume stock PostgreSQL 16.15 built-ins and settings, available privileges and resources and no hooks or concurrent changes. Registration is checked separately."]

end Temporary
end SQLean.RoutineContract.Invocation
