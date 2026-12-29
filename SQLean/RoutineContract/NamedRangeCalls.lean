import SQLean.RoutineContract.SearchPath
import SQLean.RoutineContract.OutputShape
import SQLean.InitialCatalog.TypeCreation

/-! Installed user range constructors as arguments to SQL functions.
A user range keeps its own type and multirange identity, even when its
subtype has another stock range. The constructor and the SQL body have
separate derivations because they can fail at different stages. -/
namespace SQLean.RoutineContract.NamedRangeCalls
open Advanced SelectContract
open Lean (Json toJson)

inductive Element where
  | text | int
  deriving DecidableEq, Repr

def Element.label : Element → String
  | .text => "text"
  | .int => "integer"

structure Family where
  name : Name
  multi : Name
  element : Element
  collation : Option Name
  deriving DecidableEq, Repr

/-- Reuse the CREATE TYPE judgment. Reject stock names, nonstandard
operator classes and any range with a custom support function. -/
def family? (source : String) : Option Family := do
  let syntaxTree ← (PostgresGrammar.parse source).toOption
  guard (PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree).isNone
  let .structuredType cmd@(.range path _) ← (Advanced.parse source).toOption | none
  let .ok (.range n a m b oid op col 0 constructors) ← InitialCatalog.TypeCreation.check cmd | none
  guard ((path == [n] || path == ["public",n]) && [n,a,m,b].all (fun k =>
    exactIdentifier k && !InitialCatalog.routineNames.contains k && !InitialCatalog.catalogNames.contains k) &&
    n != m && constructors.contains "range_constructor2" && constructors.contains "range_constructor3")
  match oid,op,col with
  | 25,3126,some "C" | 25,3126,some "POSIX" => return ⟨n,m,.text,col⟩
  | 23,1978,none => return ⟨n,m,.int,none⟩
  | _,_,_ => none

inductive Bound where
  | unbounded
  | word (s : String)
  | number (i : Int)
  | boolean

def bound? : Advanced.Expr → Option Bound
  | .null => some .unbounded
  | .literal (.text s) => if s.toList.contains '\u0000' then none else some (.word s)
  | .literal (.int n) => if n ≤ 2147483647 then some (.number n) else none
  | .unary .neg (.literal (.int n)) => if n ≤ 2147483648 then some (.number (-Int.ofNat n)) else none
  | .literal (.bool _) => some .boolean
  | _ => none

/-- String literals here have type unknown. Conversion of an unknown
string to int4 requires another rule. A supplied integer or boolean
has no implicit cast to the constructor's text input. -/
def match? : Element → Bound → Option Bool
  | _,.unbounded | .text,.word _ | .int,.number _ => some true
  | .int,.word _ => none
  | _,_ => some false

def reversed : Bound → Bound → Bool
  | .word l,.word u => u < l
  | .number l,.number u => u < l
  | _,_ => false

inductive Failure where
  | signature | flags | nullFlags | order | body
  deriving DecidableEq

def Failure.code : Failure → String
  | .signature => "42883"
  | .flags => "42601"
  | .nullFlags | .order => "22000"
  | .body => "42P13"

def Failure.stage : Failure → String
  | .signature => "constructor-lookup"
  | .flags | .nullFlags => "constructor-flags"
  | .order => "constructor-order"
  | .body => "body-result"

def flags : Bound → Option Failure
  | .unbounded => some .nullFlags
  | .word s => if ["[]","()","[)","(]"].contains s then none else some .flags
  | _ => some .signature

/-- Having resolved the signature, the constructor reads flags before
testing bound order. Equal endpoints are legal, including empty ranges. -/
def construct (e : Element) (l u f : Bound) : Option (Option Failure) := do
  let lo ← match? e l
  let hi ← match? e u
  if !lo || !hi then return some .signature
  if let some failure := flags f then return some failure
  return if reversed l u then some .order else none

theorem constructed {e l u f} (h : construct e l u f = some none) :
    match? e l = some true ∧ match? e u = some true ∧ flags f = none ∧ reversed l u = false := by
  cases a : match? e l <;> cases b : match? e u <;> cases ff : flags f <;> simp [construct,a,b,ff] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all

/-- Output roles are tied to one named family. PostgreSQL's anyrange
and anycompatiblerange share this substitution for one typed input. -/
inductive Role where
  | span | multi | point | vector | flag | text
  deriving DecidableEq, Repr

def Role.label (f : Family) : Role → String
  | .span => f.name
  | .multi => f.multi
  | .point => f.element.label
  | .vector => f.element.label ++ "[]"
  | .flag => "boolean"
  | .text => "text"

def declared? (b : Bool) (t : DataType) : Option Role := do
  match ← OutputShape.shape? t with
  | .range c => guard (c == b); return .span
  | .multi c => guard (c == b); return .multi
  | .elem c => guard (c == b); return .point
  | .array c => guard (c == b); return .vector
  | .bool => return .flag
  | .text => return .text
  | _ => none

structure Binding where
  compatible : Bool
  packed : Bool
  deriving DecidableEq

def Binding.shape (b : Binding) : OutputShape.Shape :=
  if b.packed then .multi b.compatible else .range b.compatible

def Binding.role (b : Binding) : Role := if b.packed then .multi else .span

variable {r : Routine} {b : Binding}

inductive Typed (r : Routine) (b : Binding) : Advanced.Expr → Role → Prop where
  | read (input : OutputShape.inputShape r x = some b.shape) : Typed r b x b.role
  | lower (input : OutputShape.inputShape r x = some b.shape) (fn : builtinName path = some "lower") :
      Typed r b (.call path [x]) .point
  | upper (input : OutputShape.inputShape r x = some b.shape) (fn : builtinName path = some "upper") :
      Typed r b (.call path [x]) .point
  | multi (single : b.packed = false) (input : OutputShape.inputShape r x = some b.shape) (fn : builtinName path = some "multirange") :
      Typed r b (.call path [x]) .multi
  | merge (packed : b.packed = true) (input : OutputShape.inputShape r x = some b.shape)
      (fn : builtinName path = some "range_merge") : Typed r b (.call path [x]) .span
  | text : Typed r b (.cast (.literal (.text s)) ⟨.text,[]⟩) .text
  | predicate (input : OutputShape.inputShape r x = some b.shape) (fn : builtinName path = some n)
      (test : n ∈ ["isempty","lower_inc","upper_inc","lower_inf","upper_inf"]) :
      Typed r b (.call path [x]) .flag
  | vector (ne : xs ≠ []) (cells : ∀ x ∈ xs, Typed r b x .point) :
      Typed r b (.array xs) .vector

abbrev Derived (r : Routine) (b : Binding) (x : Advanced.Expr) := {t : Role // Typed r b x t}

def atom? (r : Routine) (b : Binding) (e : Advanced.Expr) : Option (Derived r b e) := do
  if h : OutputShape.inputShape r e = some b.shape then return ⟨b.role,.read h⟩
  match eq : e with
  | .cast (.literal (.text _)) ⟨.text,[]⟩ => return ⟨.text,eq.symm ▸ Typed.text⟩
  | .call path [x] =>
    if h : OutputShape.inputShape r x = some b.shape then
      match fn : builtinName path with
      | some "lower" => return ⟨.point,eq.symm ▸ Typed.lower h fn⟩
      | some "upper" => return ⟨.point,eq.symm ▸ Typed.upper h fn⟩
      | some "multirange" =>
        if single : b.packed = false then return ⟨.multi,eq.symm ▸ Typed.multi single h fn⟩
        none
      | some "range_merge" =>
        if packed : b.packed = true then return ⟨.span,eq.symm ▸ Typed.merge packed h fn⟩
        none
      | some n =>
        if test : n ∈ ["isempty","lower_inc","upper_inc","lower_inf","upper_inf"] then
          return ⟨.flag,eq.symm ▸ Typed.predicate h fn test⟩
        none
      | none => none
    else none
  | _ => none

private def cells? (r : Routine) (b : Binding) : (xs : List Advanced.Expr) →
    Option (PLift (∀ x ∈ xs, Typed r b x .point))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let ⟨.point,head⟩ ← atom? r b x | none
    let rest ← cells? r b xs
    return ⟨by
      intro y hy
      rcases List.mem_cons.mp hy with same|later
      · subst y; exact head
      · exact rest.down y later⟩

def infer? (r : Routine) (b : Binding) (e : Advanced.Expr) : Option (Derived r b e) := do
  match eq : e with
  | .array (x :: xs) =>
    let cells ← cells? r b (x :: xs)
    return ⟨.vector,eq.symm ▸ Typed.vector (by simp) cells.down⟩
  | _ => atom? r b e

inductive Targets (r : Routine) (b : Binding) : List Advanced.SelectItem → List Role → Prop where
  | nil : Targets r b [] []
  | cons (head : Typed r b e t) (tail : Targets r b xs ts) :
      Targets r b (.expression e alias :: xs) (t :: ts)

def project? (r : Routine) (b : Binding) : (xs : List Advanced.SelectItem) →
    Option {ts : List Role // Targets r b xs ts}
  | [] => some ⟨[],.nil⟩
  | .expression e _ :: rest => do
    let h ← infer? r b e
    let t ← project? r b rest
    return ⟨h.val :: t.val,.cons h.property t.property⟩
  | _ => none

theorem Targets.arity {items roles} (p : Targets r b items roles) : items.length = roles.length := by
  induction p <;> simp_all

structure Body (r : Routine) where
  binding : Binding
  formal : (inputArgs r).mapM (fun a => OutputShape.shape? a.type) = some [binding.shape]
  items : List Advanced.SelectItem
  source : OutputShape.selects? r = some items
  inferred : List Role
  typed : Targets r binding items inferred
  results : List Role
  signature : (OutputShape.outputTypes r).mapM (declared? binding.compatible) = some results
  names : List Name
  width : names.length = results.length

private def body? (r : Routine) : Option (Body r) := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && polyResultDeducible r && agreesWithOutputs r &&
    r.arguments.all (fun a => a.mode != .variadic) && exactIdentifier r.name)
  let names ← match r.result with
    | .scalar _ => do guard (outputArgs r).isEmpty; pure [r.name]
    | .inferredOutput | .table _ => do
      guard ((outputArgs r).length ≥ 2)
      (outputArgs r).mapM (·.name)
    | _ => none
  guard (names.all exactIdentifier)
  let b ← match ← (inputArgs r).mapM (fun a => OutputShape.shape? a.type) with
    | [.range c] => pure (Binding.mk c false)
    | [.multi c] => pure (Binding.mk c true)
    | _ => none
  if formal : (inputArgs r).mapM (fun a => OutputShape.shape? a.type) = some [b.shape] then
    match source : OutputShape.selects? r, signature : (OutputShape.outputTypes r).mapM (declared? b.compatible) with
    | some items,some results =>
      let row ← project? r b items
      if width : names.length = results.length then
        return ⟨b,formal,items,source,row.val,row.property,results,signature,names,width⟩
      none
    | _,_ => none
  else none

structure Call where
  packed : Bool
  expanded : Bool
  lo : Bound
  hi : Bound
  flags : Bound

/-- Accept only the whole caller query. A projection of the record as
a single value and expansion of its fields in FROM are distinct. -/
def call? (r : Routine) (f : Family) (tree : Advanced.Statement) : Option Call := do
  let .query q := tree | none
  let .select s := q.body | none
  guard (q == {body := .select {items := s.items,source := s.source}})
  let (expanded,expr) ← match s.items,s.source with
    | [.expression e none],none => pure (false,e)
    | [.all none none],some (.rangeFunction e none [] false false) => pure (true,e)
    | _,_ => none
  let .call name [arg] := expr | none
  let (packed,actual) ← match arg with
    | .call path [x] => do
      guard (builtinName path == some "multirange" || path == [f.multi] || path == ["public",f.multi])
      pure (true,x)
    | _ => pure (false,arg)
  let .call constructor args := actual | none
  guard ((name == [r.name] || name == ["public",r.name]) &&
    (constructor == [f.name] || constructor == ["public",f.name]))
  match ← args.mapM bound? with
  | [l,u] => return ⟨packed,expanded,l,u,.word "[)"⟩
  | [l,u,flag] => return ⟨packed,expanded,l,u,flag⟩
  | _ => none

def Call.check (c : Call) (f : Family) := construct f.element c.lo c.hi c.flags

/-- In this environment a typed int4 or text scalar has no assignment
cast to an array, a range or its multirange. The converse may permit
assignment via I/O to a text target and does not follow. -/
inductive Incompatible : List Role → List Role → Prop where
  | point (target : t ∈ [Role.vector,.span,.multi]) : Incompatible [.point] [t]

theorem Incompatible.distinct {x y} (bad : Incompatible x y) : x ≠ y := by
  cases bad with
  | point h => simp at h; simp; grind

inductive Decision (f : Family) (c : Call) (p : Body r) where
  | constructorError (error : Failure) (failed : c.check f = some (some error))
  | typeError (constructed : c.check f = some none) (bad : Incompatible p.inferred p.results)
  | accepted (constructed : c.check f = some none) (matchesResult : p.inferred = p.results)

variable {f : Family} {c : Call} {p : Body r}

def Decision.issue : Decision f c p → Option Failure
  | .constructorError err _ => some err
  | .typeError .. => some .body
  | .accepted .. => none

def decide? (f : Family) (c : Call) (p : Body r) : Option (Decision f c p) := do
  match h : c.check f with
  | some (some err) => return .constructorError err h
  | some none =>
    if same : p.inferred = p.results then return .accepted h same
    match hi : p.inferred, hd : p.results with
    | [.point],[t] =>
      if no : t ∈ [Role.vector,.span,.multi] then
        return .typeError h (by rw [hi,hd]; exact .point no)
      none
    | _,_ => none
  | none => none

theorem Decision.sound (d : Decision f c p) (ok : d.issue = none) :
    match? f.element c.lo = some true ∧ match? f.element c.hi = some true ∧
    flags c.flags = none ∧ reversed c.lo c.hi = false ∧
    Targets r p.binding p.items p.results ∧ p.items.length = p.names.length := by
  cases d with
  | accepted made same =>
    obtain ⟨lo,hi,flagsOk,order⟩ := constructed made
    exact ⟨lo,hi,flagsOk,order,same ▸ p.typed,p.typed.arity.trans ((congrArg List.length same).trans p.width.symm)⟩
  | _ => simp [issue] at ok

theorem Decision.unique (x y : Decision f c p) : x.issue = y.issue := by
  cases x <;> cases y <;> simp [issue] <;> grind [Incompatible.distinct]

structure Checked (r : Routine) (doc : Json) (source : String) where
  registry : SearchPath.Installation r doc
  ddl : String
  supplied : doc.getObjValAs? String "routineRangeType" = .ok ddl
  family : Family
  created : family? ddl = some family
  raw : PostgresGrammar.Parsed source
  errors : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none
  tree : Advanced.Statement
  parsed : Advanced.parse source = .ok tree
  query : Call
  linked : call? r family tree = some query
  body : Body r
  matched : body.binding.packed = query.packed
  decision : Decision family query body

def check? (r : Routine) (doc : Json) (source : String) :
    Option (Checked r doc source) := do
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  let registry ← SearchPath.installation? r doc
  match supplied : doc.getObjValAs? String "routineRangeType" with
  | .ok ddl =>
    guard (doc == Json.mkObj [("tables",.arr #[]),("routineRegistry",reg),
      ("routineNamedCall",toJson source),("routineRangeType",toJson ddl)])
    let raw ← (PostgresGrammar.parse source).toOption
    if errors : PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree = none then
      match created : family? ddl, parsed : Advanced.parse source with
      | some f,.ok tree =>
        guard (![f.name,f.multi,"_" ++ f.name,"_" ++ f.multi].contains r.name)
        match linked : call? r f tree with
        | some query =>
          let body ← body? r
          if matched : body.binding.packed = query.packed then
            return ⟨registry,ddl,supplied,f,created,raw,errors,tree,parsed,query,linked,body,matched,← decide? f query body⟩
          none
        | none => none
      | _,_ => none
    else none
  | .error _ => none

/-- An endpoint read, whole-range read, array constructor and range
operation cannot derive two different roles for the same expression. -/
theorem Typed.unique {e x y} (a : Typed r b e x) (d : Typed r b e y) : x = y := by
  cases a <;> cases d <;>
    simp [OutputShape.inputShape,OutputShape.inputPosition] at * <;> grind

theorem Targets.unique {items xs ys} (x : Targets r b items xs) (y : Targets r b items ys) :
    xs = ys := by
  induction x generalizing ys with
  | nil => cases y; rfl
  | cons h _ ih =>
    cases y with
    | cons first rest => rw [h.unique first,ih rest]

/-- Once the constructor is valid, a result failure rules out any
other derivation giving the required target types in this fragment. -/
theorem Decision.noTransfer (d : Decision f c p) (made : c.check f = some none)
    (rejected : d.issue = some .body) : ¬ Targets r p.binding p.items p.results := by
  intro other
  cases d with
  | typeError _ bad => exact bad.distinct (p.typed.unique other)
  | constructorError _ failed => simp [made] at failed
  | accepted _ _ => simp [issue] at rejected

/-- The displayed descriptor uses the actual registered range names
at every matching position. The result of range_merge keeps the range
name even when a stock range uses the same subtype. -/
theorem Checked.position (x : Checked r doc source) (ok : x.decision.issue = none)
    {i : Nat} {n : Name} {t : Role} (label : x.body.names[i]? = some n)
    (target : x.body.inferred[i]? = some t) :
    (x.body.names.zipWith (fun name role => [name,Role.label x.family role]) x.body.results)[i]? =
      some [n,Role.label x.family t] := by
  have typed := (x.decision.sound ok).2.2.2.2.1
  have same := x.body.typed.unique typed
  simp [List.getElem?_zipWith,label,← same,target]


def Checked.report (x : Checked r doc source) : Json :=
  let f := x.family
  let fields := x.body.names.zipWith (fun n t => [n,Role.label f t]) x.body.results
  let cols := if x.query.expanded || fields.length == 1 then fields else [[r.name,"record"]]
  Json.mkObj ([("schema",toJson "public"),("name",toJson r.name),("range",toJson f.name),
    ("subtype",toJson f.element.label),("collation",toJson f.collation),("multirange",toJson f.multi),
    ("compatible",toJson x.body.binding.compatible),("packed",toJson x.query.packed),
    ("expanded",toJson x.query.expanded)] ++
    match x.decision.issue with
    | none => [("stage",toJson "body"),("columns",toJson cols),("bodyColumns",toJson fields)]
    | some err => [("stage",toJson err.stage),("sqlstate",toJson err.code)])

def conditions := [
  "The supplied CREATE TYPE describes the installed public range, its multirange and generated constructors. The public registry supplies the only application function. The stock pg_catalog precedes public.",
  "Assume PostgreSQL 16.15 with UTF8, stock operators and casts, no extra search path entries, hooks or temporary objects, sufficient privileges and resources. The caller evaluates the constructor before entering this SQL function."]

end SQLean.RoutineContract.NamedRangeCalls
