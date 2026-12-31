import SQLean.VisibleScalar.RowConversion
import SQLean.VisibleScalar.OidStock
import SQLean.SystemAttributeContract.Spec

/-! A call on a system attribute can look like an application to a
table alias. Check column precedence, then resolve the effective unary
argument, including stock casts and polymorphic result substitution.
The stock inventory assumes no additional types or implicit casts. -/
namespace SQLean.VisibleScalar.SystemCall
open Advanced SelectContract
open SystemAttributeContract (Native)

structure Access where
  name : Name
  schema : Option Name
  arg : E
  toText : Bool

def core? (asText : Bool) : E → Option Access
  | .call [n] [a] => some ⟨n,none,a,asText⟩
  | .call [ns,n] [a] => some ⟨n,some ns,a,asText⟩
  | .aggregate fn a false => some ⟨AggregateContract.name fn,none,a,asText⟩
  | _ => none

def access? : E → Option Access
  | .cast e t => if RowField.textCast t then core? true e else none
  | e => core? false e

/-- A visible relation introduces a composite type of the same name.
An earlier schema may shadow a stock type in function notation. -/
def stockType (s : Snapshot) (a : Access) : Bool :=
  let earlier := s.path.takeWhile (· != "pg_catalog")
  a.schema.isSome || !s.tables.any (fun t => t.name == a.name && t.schema.any earlier.contains)

/-- OID needs a different inventory, which includes the implicit binary
casts to reg* types. The remaining system types lack such casts. -/
def inventory (attr : Native) : List SystemStock.Fact :=
  if attr == .oid then OidStock.facts else SystemStock.facts

def candidates (a : Access) (attr : Native) : List SystemStock.Fact :=
  (inventory attr).filter fun f =>
    a.schema.all (· == "pg_catalog") && f.name == a.name && f.argument == attr.oidNumber

/-- Binary implicit casts out of OID. The assignment-only OID to int4
relabel is available to a function-style cast but never to a candidate
that simply takes an integer argument. -/
def oidAlias (t : Nat) : Bool :=
  [24,2202,2203,2204,2205,2206,3734,3769,4089,4096,4191].contains t

def compatible (attr : Native) (f : SystemStock.Fact) : Bool :=
  if f.kind == .cast then
    f.input == attr.oidNumber &&
      (f.output == attr.oidNumber || [19,25,1042,1043].contains f.output ||
       (attr == .oid && (oidAlias f.output || f.output == 23)))
  else
    f.input == attr.oidNumber || (attr == .oid && oidAlias f.input) ||
      [2276,2283,2776,5077,5079].contains f.input

def arrayOid : Native → Nat
  | .oid => 1028
  | .tid => 1010
  | .xid => 1011
  | .cid => 1012

/-- These single-argument declarations have two polymorphic result
forms. A bare RECORD descriptor must remain RECORD. -/
def instantiate (attr : Native) (f : SystemStock.Fact) : Option Nat :=
  match f.output with
  | 2283 => if f.input == 2283 then some attr.oidNumber else none
  | 2277 => if f.input == 2776 then some (arrayOid attr) else none
  | t => some t

def justified (attr : Native) (f : SystemStock.Fact) : Bool :=
  compatible attr f && instantiate attr f == some f.result

/-- The actual input is a known, noncomposite, non-array type. OID has
binary implicit conversions to the reg* aliases. None of those aliases
is preferred to another compatible formal type. -/
def accepts (attr : Native) (input : Nat) : Bool :=
  input == attr.oidNumber || (attr == .oid && oidAlias input) ||
    [2276,2283,2776,5077,5079].contains input

def Access.path (a : Access) (s : Snapshot) : List Name :=
  match a.schema with
  | none => s.path
  | some ns => [ns]

/-- The registry path lists usable schemas, already stripped of missing
namespaces. Outside that path a declared object must witness the schema.
An unrecognized namespace alone cannot certify a missing overload. -/
def Access.available (a : Access) (s : Snapshot) : Bool :=
  a.schema.all fun ns =>
    TableNamespace.idOK ns && (ns == "pg_catalog" || RowField.applicationSchema s ns ||
      (!ns.startsWith "pg_" && ns != "information_schema" && s.path.contains ns))

/-- Retain the declaration identity even when only its first parameter
is supplied. Non-scalar row arguments cannot receive a system attribute. -/
def declarations (s : Snapshot) (a : Access) : Option (List SystemEntry) := do
  let visible := fun schema name => name == a.name && (a.path s).contains schema
  let ordinary := s.declaredEntries.filter fun e =>
    visible e.schema e.name && (e.effective false 1).isSome
  let concrete ← ordinary.mapM fun e => do
    let inputs ← e.inputs.mapM systemScalarOid?
    let output ← match e.result with
      | some t => systemScalarOid? t
      | none => some 2278
    let variadic ← match e.variadic with
      | some t => do pure (some (← systemScalarOid? t))
      | none => some none
    pure (SystemEntry.mk e.schema e.name inputs e.kind output variadic e.defaults)
  return concrete ++ s.extended.filter (fun e => visible e.schema e.name)

/-- Omitted default parameters do not contribute to the effective
signature. Expanding a sole array input changes its type to the element. -/
def effective (e : SystemEntry) : Option Nat := do
  let first :: more := e.inputs | none
  guard (more.length ≤ e.defaults)
  return if more.isEmpty then e.variadic.getD first else first

def expanded (e : SystemEntry) : Bool :=
  e.inputs.length == 1 && e.variadic.isSome

/-- A supplied polymorphic output depends on the actual argument,
including its array type for an array-producing function. -/
def applicationResult (attr : Native) (input output : Nat) : Option Nat := do
  if [2283,2776,2277].contains output then
    guard ([2283,2776].contains input)
    return if output == 2277 then arrayOid attr else attr.oidNumber
  if [5077,5078,5079].contains output then
    guard ([5077,5079].contains input)
    return if output == 5078 then arrayOid attr else attr.oidNumber
  return output

structure Candidate where
  fact : SystemStock.Fact
  declaration : Option SystemEntry
  deriving DecidableEq, BEq

def Candidate.schema (c : Candidate) : Name :=
  (c.declaration.map SystemEntry.schema).getD "pg_catalog"

def application? (attr : Native) (e : SystemEntry) : Option (Option Candidate) := do
  let some input := effective e | return none
  if !accepts attr input then return none
  -- A polymorphic default can change the common result type. Its
  -- expression needs a separate substitution judgment.
  guard (!(e.inputs.drop 1).any fun t => [2283,2776,2277,5077,5078,5079].contains t)
  let output ← applicationResult attr input e.output
  let kind := if e.kind == .window then SystemStock.Kind.window else .scalar
  return some ⟨⟨e.name,attr.oidNumber,0,kind,input,e.output,output,expanded e,false⟩,some e⟩

def viable (attr : Native) (entries : List SystemEntry) (stock : Option SystemStock.Fact) :
    Option (List Candidate) := do
  let applications ← entries.mapM (application? attr)
  let routines := stock.toList.filterMap fun f =>
    if f.kind == .cast then none else some (Candidate.mk f none)
  return routines ++ applications.filterMap id

/-- Only identical effective signatures can hide each other. Schema
position is compared first. Within a schema a fixed signature beats an
expanded variadic signature. Same-level default collisions remain tied. -/
def shadows (path : List Name) (x y : Candidate) : Bool :=
  x.fact.input == y.fact.input &&
    (path.idxOf x.schema < path.idxOf y.schema ||
      (x.schema == y.schema && !x.fact.variadic && y.fact.variadic))

def survivors (path : List Name) (pool : List Candidate) :=
  pool.filter fun c => !pool.any (fun other => shadows path other c)

theorem survives_iff {path pool} (c : Candidate) :
    c ∈ survivors path pool ↔ c ∈ pool ∧ ∀ other ∈ pool, shadows path other c = false := by
  simp [survivors]

/-- PostgreSQL first looks for an exact routine, then checks function
notation for a visible type-name cast, then compares implicit matches.
A cast is never in the routine list, even when its input OID is exact. -/
def rank (s : Snapshot) (a : Access) (attr : Native) (stock : Option SystemStock.Fact)
    (pool : List Candidate) : List Candidate :=
  let live := survivors (a.path s) pool
  let exact := live.filter fun c => c.fact.input == attr.oidNumber
  if !exact.isEmpty then exact
  else match stock with
    | some f => if decide (f.kind = .cast) && stockType s a then [⟨f,none⟩] else live
    | none => live

theorem exact_precedence {s : Snapshot} {a : Access} {attr : Native} {stock pool} (c : Candidate)
    (live : c ∈ survivors (a.path s) pool) (exact : c.fact.input = attr.oidNumber) :
    c ∈ rank s a attr stock pool := by
  have mem : c ∈ (survivors (a.path s) pool).filter (fun x => x.fact.input == attr.oidNumber) :=
    List.mem_filter.mpr ⟨live,by simp [exact]⟩
  have present := List.ne_nil_of_mem mem
  simpa [rank,present] using mem

/-- A missing call excludes every unhidden declaration and a visible
type-name cast. An unavailable cast alone cannot exclude a routine. -/
theorem rank_empty_iff {s a attr stock pool} :
    rank s a attr stock pool = [] ↔
      survivors (a.path s) pool = [] ∧
      ∀ f, stock = some f → f.kind ≠ .cast ∨ stockType s a = false := by
  unfold rank
  dsimp only
  split
  · rename_i nonempty
    have no : survivors (a.path s) pool ≠ [] := by
      intro empty
      simp [empty] at nonempty
    simp [no] at nonempty ⊢
    exact nonempty
  · cases stock with
    | none => simp
    | some f =>
      by_cases hk : f.kind = .cast <;> cases stockType s a <;> simp [hk]

/-- Omitting defaults or expanding an array cannot change the actual
column type used for polymorphic return-type substitution. -/
theorem application_sound {attr e c} (built : application? attr e = some (some c)) :
    c.declaration = some e ∧ effective e = some c.fact.input ∧
    accepts attr c.fact.input = true ∧ c.fact.argument = attr.oidNumber ∧
    applicationResult attr c.fact.input e.output = some c.fact.result := by
  unfold application? at built
  cases he : effective e with
  | none => simp [he] at built
  | some input =>
    cases ha : accepts attr input with
    | false => simp [he,ha] at built
    | true =>
      simp [he,ha,guard] at built
      split at built
      · cases h : applicationResult attr input e.output <;> simp [h] at built
        subst c
        simp [ha,h]
      · contradiction

structure Binding (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : Access
  parsed : access? term = some ref
  id : RelationIdentity
  key : Name
  attr : Native
  nullExtended : Bool
  hidden : SystemAttributeContract.hiddenField? scope (.expression ref.arg none) =
    some (.system id key key attr nullExtended)
  bounded : TableNamespace.idOK ref.name = true
  witnessed : ref.available s = true
  stock : Option SystemStock.Fact
  unique : candidates ref attr = stock.toList
  checked : stock.all (justified attr) = true
  entries : List SystemEntry
  complete : declarations s ref = some entries
  matchesAtArity : List Candidate
  viableInputs : viable attr entries stock = some matchesAtArity
  choices : List Candidate
  precedence : rank s ref attr stock matchesAtArity = choices

def Binding.winner {s scope} (b : Binding s scope) : Option Candidate :=
  match b.choices with
  | [c] => some c
  | _ => none

def Binding.selected {s scope} (b : Binding s scope) := b.winner.map Candidate.fact

def Binding.application {s scope} (b : Binding s scope) := b.winner.bind Candidate.declaration

theorem Binding.stock_iff {s scope} (b : Binding s scope) (f : SystemStock.Fact) :
    b.stock = some f ↔ f ∈ inventory b.attr ∧ b.ref.schema.all (· == "pg_catalog") = true ∧ f.name = b.ref.name ∧ f.argument = b.attr.oidNumber := by
  have mem : f ∈ candidates b.ref b.attr ↔ f ∈ inventory b.attr ∧
      b.ref.schema.all (· == "pg_catalog") = true ∧ f.name = b.ref.name ∧ f.argument = b.attr.oidNumber := by simp [candidates,and_assoc]
  rw [b.unique] at mem
  simpa using mem

theorem Binding.resolution {s scope} (b : Binding s scope) {f : SystemStock.Fact}
    (found : b.stock = some f) :
    compatible b.attr f = true ∧ instantiate b.attr f = some f.result := by
  have h := b.checked
  simp [found,justified] at h
  exact h

theorem Binding.noExact {s scope} (b : Binding s scope) (missing : b.choices = [])
    {c : Candidate} (live : c ∈ survivors (b.ref.path s) b.matchesAtArity) :
    c.fact.input ≠ b.attr.oidNumber := by
  intro equal
  have hit := exact_precedence (stock := b.stock) c live equal
  rw [b.precedence,missing] at hit
  contradiction

theorem Binding.deterministic {s scope} (a b : Binding s scope)
    (ref : a.ref = b.ref) (arg : a.attr = b.attr) : a.choices = b.choices := by
  have same := a.unique
  rw [ref,arg,b.unique] at same
  have stock : b.stock = a.stock := by
    cases h₁ : b.stock <;> cases h₂ : a.stock <;> simp_all
  have inv := a.complete
  rw [ref,b.complete] at inv
  have apps := Option.some.inj inv
  have matched := a.viableInputs
  rw [arg,← apps,← stock,b.viableInputs] at matched
  rw [← a.precedence,← b.precedence,ref,arg,← stock,← Option.some.inj matched]

def bind? (s : Snapshot) (scope : SelectContract.Scope) (term : E) :
    Option (Binding s scope) := do
  match parsed : access? term with
  | none => none
  | some ref =>
    match hidden : SystemAttributeContract.hiddenField? scope (.expression ref.arg none) with
    | some (.system id label key attr nullable) =>
      if same : label = key then
        let stock := if ref.schema.any (· != "pg_catalog") then none
          else if attr == .oid then OidStock.lookup ref.name
          else SystemStock.lookup ref.name attr.oidNumber
        if ok : TableNamespace.idOK ref.name ∧ ref.available s ∧
            candidates ref attr = stock.toList ∧ stock.all (justified attr) then
          match complete : declarations s ref with
          | none => none
          | some entries =>
            match compatibleInputs : viable attr entries stock with
            | none => none
            | some found =>
              return ⟨term,ref,parsed,id,key,attr,nullable,same ▸ hidden,ok.1,ok.2.1,
                stock,ok.2.2.1,ok.2.2.2,entries,complete,found,compatibleInputs,_,rfl⟩
      none
    | _ => none

/-- Preserve the exposed non-collatable result of a direct projection,
including system arrays, set-returning routines and pseudo-types.
Only results with a scalar representation can be composed further. -/
def nativeResult : Nat → Option Name
  | 24 => some "regproc"
  | 26 => some "oid"
  | 27 => some "tid"
  | 28 => some "xid"
  | 29 => some "cid"
  | 1010 => some "tid[]"
  | 1011 => some "xid[]"
  | 1012 => some "cid[]"
  | 1028 => some "oid[]"
  | 2202 => some "regprocedure"
  | 2203 => some "regoper"
  | 2204 => some "regoperator"
  | 2205 => some "regclass"
  | 2249 => some "record"
  | 2275 => some "cstring"
  | 2278 => some "void"
  | 3734 => some "regconfig"
  | 3769 => some "regdictionary"
  | 4089 => some "regnamespace"
  | 4096 => some "regrole"
  | 4191 => some "regcollation"
  | _ => none

def scalarResult : Nat → Option ScalarType
  | 16 => some .bool
  | 17 => some .bytea
  | 19 => some .name
  | 20 => some .int64
  | 23 => some .int32
  | 25 => some .text
  | 26 => some (.catalogAtom .oid)
  | 27 => some (.catalogAtom .tid)
  | 28 => some (.catalogAtom .xid)
  | 114 => some .json
  | 701 => some .doublePrecision
  | 1009 => some (.array .text)
  | 1042 => some (.char [])
  | 1043 => some (.varchar [])
  | 1184 => some (.timestampTZ [])
  | 2206 => some (.catalogAtom .regtype)
  | 3802 => some .jsonb
  | other => InitialCatalog.FunctionInventory.scalar other

def Binding.aggregate {s scope} (b : Binding s scope) : Bool :=
  b.selected.any (·.kind == .aggregate)

/-- A plain call lacks OVER and WITHIN GROUP. Aggregates are checked at
their original syntactic position before applying any outer text cast. -/
def Binding.outcome {s scope} (b : Binding s scope) (inFilter : Bool) :
    Option (Except String OutputColumn) := do
  if b.choices.length > 1 then return .error "42725"
  let some f := b.selected | return .error "42883"
  if b.application.any (·.kind == .procedure) then return .error "42809"
  match f.kind with
  | .ordered | .hypothetical | .window => return .error "42809"
  | .aggregate => if inFilter then return .error "42803"
  | .scalar | .cast => pure ()
  guard (!f.many)
  if b.ref.toText then
    guard ((scalarResult f.result).isSome || (nativeResult f.result).isSome)
    let col := RowField.column .text
    return .ok (if f.result == 19 then {col with collation := some .c} else col)
  return .ok (RowField.column (← scalarResult f.result))

end SQLean.VisibleScalar.SystemCall
