import SQLean.RoutineContract.RangeFilters

/-! ORDER BY over one function in FROM. Resolve SQL92 positions and
output labels before ordinary input expressions. The row descriptor,
ordinals, sort references and first failing key are kept separate. -/
namespace SQLean.RoutineContract.RangeOrder
open Advanced SelectContract RangeProjection
open Lean (Json toJson)

inductive Unary where
  | nullTest (negated row : Bool)
  | truth (value : Option Bool) (negated : Bool)
  | negate
  deriving BEq, DecidableEq

/-- Field identity survives renaming and repeated star expansion. A
one-column scalar relation can be referenced by its range name. A
caller-specified RECORD retains whole-row identity even at width one. -/
inductive Origin where
  | field (position : Nat)
  | whole
  | truth (value : Bool)
  | nullValue (resolved : Bool)
  | unary (op : Unary) (arg : Origin)
  | opaque
  deriving BEq, DecidableEq

deriving instance ReflBEq, LawfulBEq for Unary
deriving instance ReflBEq, LawfulBEq for Origin

/-- PostgreSQL transforms a DISTINCT comparison against bare NULL
to a scalar null test. A row null test also inspects the fields. -/
def transform (op : Test) (arg : Origin) : Origin :=
  if arg == .opaque then .opaque else
  .unary (match op with
    | .nullTest neg => .nullTest neg (arg == .whole)
    | .distinct _ neg => .nullTest (!neg) false
    | .truth b neg => .truth b neg
    | .negate => .negate) arg

theorem scalarNull (i : Nat) (first neg : Bool) :
    transform (.distinct first neg) (.field i) =
      transform (.nullTest (!neg)) (.field i) := by rfl

theorem rowNull (first neg : Bool) :
    transform (.distinct first neg) .whole ≠
      transform (.nullTest (!neg)) .whole := by
  cases first <;> cases neg <;> decide

private def identityOf (s : Source) : Term → Origin
  | .reference _ name =>
    match s.namespace_.output.zipIdx.filter (fun p => p.1.name == name) with
    | [p] => .field p.2
    | _ => if !s.anonymous && s.namespace_.output.length == 1 then .field 0 else .whole
  | .constant none => .nullValue false
  | .constant (some b) => .truth b
  | .unary op x => transform op (identityOf s x)
  | .logical .. => .opaque

def origin (s : Source) (e : Advanced.Expr) : Origin :=
  match readTerm? e with
  | some t => identityOf s t.val
  | none => .opaque

def expand (s : Source) : Advanced.SelectItem → List Origin
  | .all q _ => (List.range (s.namespace_.starColumns q).length).map Origin.field
  | .expression e _ => [origin s e]

theorem expanded (h : Projects s items cols) :
    (items.flatMap (expand s)).length = cols.length := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    cases head <;> simp [expand,ih]

structure Context where
  distinct : Bool
  scope : Source
  output : List OutputColumn
  origins : List Origin
  aligned : origins.length = output.length

inductive Site where
  | ordinal | label | input
  deriving BEq, DecidableEq

structure Key where
  site : Site
  index : Option Nat
  column : OutputColumn
  identity : Origin

/-- Only an output target can change from an unknown NULL to text
during SQL92 resolution. The history records those selected targets. -/
abbrev History := List Nat

def Key.advance (k : Key) (seen : History) : History := k.index.toList ++ seen

def Context.identity (c : Context) (seen : History) (i : Nat) : Origin :=
  match c.origins[i]? with
  | some (.nullValue _) => .nullValue (seen.contains i)
  | other => other.getD .opaque

inductive Request where
  | target (key : Key)
  | input
  | error (state : String)

private def selected (c : Context) (seen : History) (site : Site)
    (col : OutputColumn) (i : Nat) : Request :=
  .target ⟨site,some i,col,c.identity seen i⟩

/-- Repeated labels denote the first target only for equal transformed
expressions. Compound expressions without an identity stay undecided.
An ordinal always refers to a visible target, never a hidden sort key. -/
def request? (c : Context) (seen : History) (e : Advanced.Expr) : Option Request := do
  match sortSyntax e with
  | .integer n =>
    if n ≤ 0 then return .error "42P10"
    let i := n.toNat - 1
    let some col := c.output[i]? | return .error "42P10"
    return selected c seen .ordinal col i
  | .numericConstant | .otherConstant => return .error "42601"
  | .expression =>
    let .column none name none := e | return .input
    let (col,i) :: rest := c.output.zipIdx.filter (fun p => p.1.name == name) | return .input
    unless rest.isEmpty do
      let a := c.identity seen i
      guard (a != .opaque && rest.all fun p => c.identity seen p.2 != .opaque)
      if rest.any (fun p => c.identity seen p.2 != a) then return .error "42702"
    return selected c seen .label col i

def inputKey (s : Source) (e : Advanced.Expr) (col : OutputColumn) : Key :=
  ⟨.input,none,col,origin s e⟩

/-- SQL99 fallback requires evidence that there is no competing
output label. The expression is typed only in the input namespace. -/
inductive ResolvesKey (c : Context) (seen : History) (e : Advanced.Expr) : Key → Prop where
  | output (entry : request? c seen e = some (.target k)) : ResolvesKey c seen e k
  | input (fallback : request? c seen e = some .input)
      (parsed : readTerm? e = some t) (ok : Typed c.scope t.val col) :
      ResolvesKey c seen e (inputKey c.scope e col)

theorem ResolvesKey.unique (a : ResolvesKey c seen e k) (b : ResolvesKey c seen e other) :
    k = other := by
  cases a with
  | output h =>
    cases b with
    | output g => exact Request.target.inj (Option.some.inj (h.symm.trans g))
    | input g => cases h.symm.trans g
  | input h t ok =>
    cases b with
    | output g => cases h.symm.trans g
    | input g u next =>
      cases Option.some.inj (t.symm.trans u)
      rw [ok.unique next]

private theorem labelBound {cols : List OutputColumn} {p : OutputColumn × Nat → Bool}
    (h : cols.zipIdx.filter p = (col,i) :: rest) : i < cols.length := by
  have member : (col,i) ∈ cols.zipIdx.filter p := by rw [h]; exact List.mem_cons_self
  simpa using (List.mem_zipIdx (List.mem_filter.mp member).1).2.1

/-- A resolved key either denotes a visible target or comes from the
input. No output reference can fall in the hidden part of the list. -/
theorem ResolvesKey.position (h : ResolvesKey c seen e k) :
    match k.index with
    | some i => i < c.output.length
    | none => k.site = .input := by
  cases h with
  | input => rfl
  | output found =>
    unfold request? at found
    simp only [bind, Option.bind, pure, Pure.pure, selected] at found
    repeat' split at found
    all_goals cases found
    · rename_i heq
      exact (List.getElem?_eq_some_iff.mp heq).choose
    all_goals
      apply labelBound
      assumption

/-- A previously attached hidden sort target cannot shift a later
ordinal or extend its upper bound. The history here is arbitrary. -/
theorem ResolvesKey.ordinal (h : ResolvesKey c seen e k)
    (literal : sortSyntax e = .integer n) (positive : 0 < n)
    (atIndex : c.output[n.toNat - 1]? = some col) :
    k.site = .ordinal ∧ k.index = some (n.toNat - 1) ∧ k.column = col := by
  have bound : ResolvesKey c seen e
      ⟨.ordinal,some (n.toNat - 1),col,c.identity seen (n.toNat - 1)⟩ := by
    apply ResolvesKey.output
    simp [request?,literal,Int.not_le.mpr positive,atIndex,selected]
  rw [h.unique bound]
  exact ⟨rfl,rfl,rfl⟩

/-- A unique output label shadows an identically named input field.
No assumption on the input namespace or the other labels is needed. -/
theorem ResolvesKey.shadow (h : ResolvesKey c seen (.column none n) k)
    (unique : c.output.zipIdx.filter (fun p => p.1.name == n) = [(col,i)]) :
    k.site = .label ∧ k.index = some i ∧ k.column = col := by
  have bound : ResolvesKey c seen (.column none n)
      ⟨.label,some i,col,c.identity seen i⟩ := by
    apply ResolvesKey.output
    simp [request?,sortSyntax,unique,selected]
  rw [h.unique bound]
  exact ⟨rfl,rfl,rfl⟩

def sortable (c : Context) (col : OutputColumn) : Bool :=
  col.type.base.orderable &&
    (col.type.base != .catalogAtom .anonymousRecord ||
      c.scope.namespace_.output.all (fun a => a.type.base.orderable))

structure Bound (c : Context) (seen : History) (e : Advanced.Expr) (k : Key) : Prop where
  found : ResolvesKey c seen e k
  operator : sortable c k.column = true

inductive Denied (c : Context) (seen : History) (e : Advanced.Expr) : String → Prop where
  | request (bad : request? c seen e = some (.error code)) : Denied c seen e code
  | expression (fallback : request? c seen e = some .input)
      (parsed : readTerm? e = some t) (err : Failed c.scope t.val code) : Denied c seen e code

theorem Denied.excludes (d : Denied c seen e code) : ¬ ResolvesKey c seen e k := by
  intro h
  cases d with
  | request bad =>
    cases h with
    | output g | input g => cases bad.symm.trans g
  | expression bad p err =>
    cases h with
    | output g => cases bad.symm.trans g
    | input _ q ok =>
      cases Option.some.inj (p.symm.trans q)
      exact err.excludes ok

theorem Denied.unique (a : Denied c seen e code) (b : Denied c seen e other) : code = other := by
  cases a with
  | request bad =>
    cases b with
    | request g => exact Request.error.inj (Option.some.inj (bad.symm.trans g))
    | expression g => cases bad.symm.trans g
  | expression bad p err =>
    cases b with
    | request g => cases bad.symm.trans g
    | expression _ q next =>
      cases Option.some.inj (p.symm.trans q)
      exact err.unique next

inductive Verdict (c : Context) (seen : History) (e : Advanced.Expr) where
  | yes (key : Key) (ok : Bound c seen e key)
  | no (code : String) (bad : Denied c seen e code)

private def bindSortable? (k : Key) (h : ResolvesKey c seen e k) : Option (Verdict c seen e) :=
  if op : sortable c k.column then some (.yes k ⟨h,op⟩) else none

def decide? (c : Context) (seen : History) (e : Advanced.Expr) : Option (Verdict c seen e) := do
  match parsed : request? c seen e with
  | none => none
  | some (.error code) => return .no code (.request parsed)
  | some (.target k) => bindSortable? k (.output parsed)
  | some .input =>
    let some ⟨term,tree⟩ := (readTerm? e).attach | none
    match ← infer? c.scope term.val with
    | .no code bad => return .no code (.expression parsed tree bad)
    | .yes _ ok => bindSortable? _ (.input parsed tree ok)

/-- Each later key sees every previous SQL92 resolution. -/
inductive Orders (c : Context) : History → List Advanced.OrderBy → List Key → Prop where
  | nil : Orders c seen [] []
  | cons (head : Bound c seen item.expr k) (next : Orders c (k.advance seen) items ks) :
      Orders c seen (item :: items) (k :: ks)

theorem Orders.unique (a : Orders c seen items ks) (b : Orders c seen items ys) :
    ks = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons head _ ih =>
    cases b with
    | cons other rest =>
      cases head.found.unique other.found
      rw [ih rest]

theorem Orders.length (a : Orders c seen items ks) : ks.length = items.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

inductive Refused (c : Context) : History → List Advanced.OrderBy → Nat → String → Prop where
  | here (bad : Denied c seen item.expr code) : Refused c seen (item :: items) 0 code
  | later (head : Bound c seen item.expr k) (next : Refused c (k.advance seen) items i code) :
      Refused c seen (item :: items) (i+1) code

theorem Refused.excludes (d : Refused c seen items i code) : ¬ Orders c seen items ks := by
  intro h
  induction d generalizing ks with
  | here bad => cases h with | cons ok _ => exact bad.excludes ok.found
  | later head _ ih =>
    cases h with
    | cons other rest =>
      cases head.found.unique other.found
      exact ih rest

theorem Refused.first (a : Refused c seen items i code) (b : Refused c seen items j other) :
    i = j ∧ code = other := by
  induction a generalizing j with
  | here bad =>
    cases b with
    | here d => exact ⟨rfl,bad.unique d⟩
    | later h _ => exact False.elim (bad.excludes h.found)
  | later h _ ih =>
    cases b with
    | here bad => exact False.elim (bad.excludes h.found)
    | later g rest =>
      cases h.found.unique g.found
      exact ⟨congrArg Nat.succ (ih rest).1,(ih rest).2⟩

inductive Decision (c : Context) (seen : History) (items : List Advanced.OrderBy) where
  | ok (keys : List Key) (proof : Orders c seen items keys)
  | error (i : Nat) (code : String) (proof : Refused c seen items i code)

def bind? (c : Context) (seen : History) :
    (items : List Advanced.OrderBy) → Option (Decision c seen items)
  | [] => some (.ok [] .nil)
  | item :: items => do
    match ← decide? c seen item.expr with
    | .no code err => return .error 0 code (.here err)
    | .yes k head =>
      match ← bind? c (k.advance seen) items with
      | .ok ks next => return .ok (k :: ks) (.cons head next)
      | .error i code next => return .error (i+1) code (.later head next)

/-- A sort expression absent from the target list can add a hidden
entry. Count distinct unprojected known expressions exactly. Reserve
at most one additional slot for each expression with AND or OR. -/
def hiddenOrigins (c : Context) (ks : List Key) : List Origin :=
  (ks.filterMap fun k =>
    if k.site == .input && k.identity != .opaque && !c.origins.contains k.identity
    then some k.identity else none).eraseDups

def hidden (c : Context) (ks : List Key) : Nat := (hiddenOrigins c ks).length

def uncertain (ks : List Key) : Nat :=
  (ks.filter (fun k => k.site == .input && k.identity == .opaque)).length

/-- DISTINCT additionally needs equality on every projected column
and prevents sorting on a hidden expression. Stock ordering witnesses
suffice for equality here. -/
abbrev Fits (c : Context) (ks : List Key) (extra : Nat) : Prop :=
  c.output.length + hidden c ks + extra ≤ 1664 ∧
    (c.distinct = true → hidden c ks + extra = 0 ∧ c.output.all (sortable c) = true)

def overflowCode (c : Context) (ks : List Key) : String :=
  if c.distinct && hidden c ks != 0 then "42P10" else "54011"

inductive Result (c : Context) (items : List Advanced.OrderBy) where
  | ordered (ks : List Key) (ok : Orders c [] items ks)
      (bounded : ∀ n, n ≤ uncertain ks → Fits c ks n)
  | wide (ks : List Key) (ok : Orders c [] items ks) (overflow : ∀ n, ¬ Fits c ks n)
  | failed (i : Nat) (code : String) (bad : Refused c [] items i code)

def Result.sqlstate (r : Result c items) : Option String :=
  match r with
  | .ordered .. => none
  | .wide ks _ _ => some (overflowCode c ks)
  | .failed _ code _ => some code

/-- If an unknown number of compound sort expressions coincides with
projected expressions, certify only decisions valid for every count. -/
theorem Result.correct (r : Result c items) (extra : List Key → Nat)
    (within : ∀ ks, extra ks ≤ uncertain ks) :
    r.sqlstate = none ↔ ∃ ks, Orders c [] items ks ∧ Fits c ks (extra ks) := by
  cases r with
  | ordered ks ok bounded => exact iff_of_true rfl ⟨ks,ok,bounded _ (within ks)⟩
  | wide ks ok overflow =>
    refine iff_of_false (by simp [sqlstate]) ?_
    rintro ⟨other,proof,h⟩
    cases ok.unique proof
    exact overflow _ h
  | failed i code bad =>
    refine iff_of_false (by simp [sqlstate]) ?_
    rintro ⟨_,proof,_⟩
    exact bad.excludes proof

def checkList? (c : Context) (items : List Advanced.OrderBy) : Option (Result c items) := do
  match ← bind? c [] items with
  | .error i code bad => return .failed i code bad
  | .ok ks ok =>
    if h : Fits c ks (uncertain ks) then
      return .ordered ks ok (fun n le => by
        refine ⟨Nat.le_trans (Nat.add_le_add_left le _) h.1,fun d => ?_⟩
        obtain ⟨sum,all⟩ := h.2 d
        exact ⟨by omega,all⟩)
    if d : c.distinct = true then
      if h : 0 < hidden c ks then
        return .wide ks ok (fun _ f => by have := (f.2 d).1; omega)
      guard (uncertain ks == 0 && c.output.all (sortable c))
    if h : c.output.length + hidden c ks > 1664 then
      return .wide ks ok (fun _ f => by have := f.1; omega)
    none

theorem Result.agree (r s : Result c items) : r.sqlstate = s.sqlstate := by
  cases r with
  | failed _ _ bad =>
    cases s with
    | failed _ _ other => simp [sqlstate,(bad.first other).2]
    | wide _ p _ | ordered _ p _ => exact False.elim (bad.excludes p)
  | ordered ks ok bounded =>
    cases s with
    | failed _ _ bad => exact False.elim (bad.excludes ok)
    | ordered => rfl
    | wide _ p h =>
      cases ok.unique p
      exact False.elim (h 0 (bounded 0 (Nat.zero_le _)))
  | wide _ ok h =>
    cases s with
    | failed _ _ bad => exact False.elim (bad.excludes ok)
    | wide _ p _ => cases ok.unique p; rfl
    | ordered _ p bounded =>
      cases ok.unique p
      exact False.elim (h 0 (bounded 0 (Nat.zero_le _)))

def keys (tree : Advanced.Statement) : List Advanced.OrderBy :=
  ((NamedArguments.rangeQuery? tree).map (·.orderBy)).getD []

def distinct (tree : Advanced.Statement) : Bool :=
  (NamedArguments.rangeQuery? tree).any fun q => match q.body with
    | .select s => s.distinct
    | _ => false

def distinctKeys (tree : Advanced.Statement) : List Advanced.Expr :=
  match NamedArguments.rangeQuery? tree with
  | some {body := .select s,..} => s.distinctOn
  | _ => []

def needed (tree : Advanced.Statement) : Bool := distinct tree || !(keys tree).isEmpty

def context (tree : Advanced.Statement) (h : Projects s items cols) : Context :=
  ⟨distinct tree,s,cols,items.flatMap (expand s),expanded h⟩

structure Certificate (tree : Advanced.Statement) (visible : Option Source) where
  projection : RangeProjection.Certificate tree visible
  cols : List OutputColumn
  proof : Projects projection.scope projection.items cols
  stock : (keys tree).all (·.direction.stock) = true
  result : Result (context tree proof) (keys tree)

def check? (p : RangeProjection.Certificate tree visible) : Option (Certificate tree visible) := do
  guard (needed tree && (distinctKeys tree).isEmpty)
  let .bound cols proof := p.result | none
  if h : (keys tree).all (·.direction.stock) then
    return ⟨p,cols,proof,h,← checkList? (context tree proof) (keys tree)⟩
  none

theorem context_eq (tree : Advanced.Statement) (a : Projects s items cols) (b : Projects t others out)
    (same : s = t) (sameItems : items = others) : context tree a = context tree b := by
  subst t others
  cases a.unique b
  rfl

theorem Certificate.aligned (a b : Certificate tree visible) : context tree a.proof = context tree b.proof :=
  context_eq tree a.proof b.proof (Option.some.inj (a.projection.seen.symm.trans b.projection.seen))
    (Option.some.inj (a.projection.written.symm.trans b.projection.written))

private theorem sameResult (r : Result c items) (s : Result d items) (h : c = d) :
    r.sqlstate = s.sqlstate := by
  subst d
  exact r.agree s

theorem Certificate.agree (a b : Certificate tree visible) :
    a.result.sqlstate = b.result.sqlstate := sameResult a.result b.result (a.aligned b)

def Certificate.issue (cert : Certificate tree visible) : Option Diagnostic :=
  cert.result.sqlstate.map fun code => ⟨"postgresql." ++ code,if code == "54011" then
    "Too many targets including hidden sort keys" else "Invalid function range ORDER BY"⟩

private def keyReport (pair : Key × Advanced.OrderBy) : Json :=
  let (key,item) := pair
  let site := match key.site with
    | .ordinal => "ordinal"
    | .label => "label"
    | .input => "input"
  let ty := key.column.type.base
  let label := if ty == .catalogAtom .anonymousRecord then "record" else UnknownArguments.label ty.unmodified
  let desc := item.direction.descending
  Json.mkObj ([("source",toJson site),("type",toJson label),("descending",toJson desc),
    ("nullsFirst",toJson (item.nullsFirst.getD desc))] ++
    key.index.toList.map (fun i => ("targetIndex",toJson i)))

def Certificate.report (cert : Certificate tree visible) : Json :=
  match cert.result with
  | .failed i code _ => Json.mkObj [("keyIndex",toJson i),("sqlstate",toJson code)]
  | .wide ks _ _ => Json.mkObj [("sqlstate",toJson (overflowCode (context tree cert.proof) ks)),
      ("minimumWidth",toJson (cert.cols.length + hidden (context tree cert.proof) ks))]
  | .ordered ks _ _ => Json.mkObj [("distinct",toJson (distinct tree)),
      ("keys",toJson ((ks.zip (keys tree)).map keyReport))]

def conditions := [
  "ORDER BY and DISTINCT assume stock PostgreSQL ordering, equality operators and compatible collations. The sort keys describe binding. Result values and the order among tied rows remain external."]

end SQLean.RoutineContract.RangeOrder
