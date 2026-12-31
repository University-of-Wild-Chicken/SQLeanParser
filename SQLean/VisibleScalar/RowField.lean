import SQLean.VisibleScalar.Checker
import SQLean.VisibleScalar.RowStock
import SQLean.AggregateContract.Spec
import SQLean.InitialCatalog.Routines

/-! PostgreSQL first looks for an exposed column of a qualified relation.
A missing field can instead denote a function applied to the whole row.
The snapshot contains ordinary application tables, the stock cast catalog,
and a complete list of installed application routines. -/
namespace SQLean.VisibleScalar.RowField
open Advanced SelectContract

def systemColumn (name : Name) : Bool :=
  ["ctid","tableoid","xmin","xmax","cmin","cmax"].contains name

/-- An application declaration can be skipped only when it cannot take
one argument or its sole effective input is a known concrete scalar or
array. This also covers omitted defaults and unmarked VARIADIC calls. -/
def excludesRow (entry : Entry) : Bool :=
  match entry.effective false 1 with
  | none => true
  | some [t] => rankingInput t || additionalInput t
  | _ => false

def clear (s : Snapshot) (name : Name) : Bool :=
  -- A polymorphic declaration in the system-call registry can also
  -- accept a whole row. Its name must block a field-absence judgment.
  !s.extended.any (fun e => e.name == name && s.path.contains e.schema) &&
    s.entries.all fun entry => entry.name != name || excludesRow entry

/-- The enclosing SELECT restricts a derived relation to literal VALUES.
Neither source can introduce an inherited row type or a custom cast. -/
def source? (scope : SelectContract.Scope) (q : Name) (ns : Option Name) :
    Option RelationNamespace := do
  let ordinary := fun n => TableNamespace.idOK n && !n.startsWith "pg_" && n != "information_schema"
  guard (TableNamespace.idOK q && ns.all ordinary)
  let [r] := scope.matchingRelations q ns | none
  guard (!r.nullable)
  match r.origin with
  | .base id =>
    guard (id.schema.all ordinary && !id.name.startsWith "pg_")
  | .derived => pure ()
  | _ => none
  return r

def unclaimed (r : RelationNamespace) (name : Name) : Bool :=
  TableNamespace.idOK name && !r.columns.any (·.name == name) &&
    !(r.origin.isBase && systemColumn name)

/-- A different named composite does not implicitly convert to the input
table type. An anonymous RECORD, in contrast, can undergo field-by-field
conversion. In that case absence of a name match on the table is insufficient. -/
def excludesNamed (s : Snapshot) (r : RelationNamespace) (name : Name) : Bool :=
  s.rows.all fun e => e.name != name || !e.unary ||
    (r.origin.base?.any fun id => id.schema.isSome && id != e.row)

def vacant (s : Snapshot) (scope : SelectContract.Scope) (q n : Name) (ns : Option Name) : Bool :=
  clear s n && (source? scope q ns).any fun r =>
    unclaimed r n && excludesNamed s r n && !(r.origin == .derived && n == "record" && s.stockRecord)

/-- Actual system columns on a physical table, and an unqualified
whole-row alias, can be printed by an explicit text cast. Unqualified
names still give priority to real columns and system attributes. -/
def printable (scope : SelectContract.Scope) (qualifier : Option Name) (name : Name)
    (ns : Option Name) : Bool := Id.run do
  unless TableNamespace.idOK name && !(scope.columns qualifier ns).any (·.name == name) do
    return false
  match qualifier with
  | some q => return systemColumn name && (source? scope q ns).any (·.origin.isBase)
  | none =>
    unless ns.isNone do return false
    let [r] := scope.relations | return false
    return (r.origin.isBase && systemColumn name && (source? scope r.name none).isSome) ||
      (source? scope name none).isSome

structure Access where
  qualifier : Name
  schema : Option Name
  name : Name
  toText : Bool

def textCast (t : Advanced.DataType) : Bool :=
  decide (DataTypeWellFormed t) && concreteType t == some .text

def access? : E → Option Access
  | .column (some q) n ns => some ⟨q,ns,n,false⟩
  | .cast (.column (some q) n ns) t => if textCast t then some ⟨q,ns,n,true⟩ else none
  | _ => none

def rowText (scope : SelectContract.Scope) : E → Bool
  | .cast (.column q n ns) t => textCast t && printable scope q n ns
  | _ => false

/-- The type name record itself is a no-op coercion on a literal VALUES
row. A physical table contributes its named type, not RECORD. -/
structure RecordCast (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : Access
  syntaxMatches : access? term = some ref
  identity : ref.name = "record"
  visible : s.stockRecord = true
  derived : (source? scope ref.qualifier ref.schema).any
    (fun r => r.origin == .derived && unclaimed r ref.name) = true

def recordCast? (s : Snapshot) (scope : SelectContract.Scope) (term : E) : Option (RecordCast s scope) := do
  match parsed : access? term with
  | none => none
  | some ref =>
    if identity : ref.name = "record" then
      if derived : (source? scope ref.qualifier ref.schema).any
          (fun r => r.origin == .derived && unclaimed r ref.name) = true then
        if visible : s.stockRecord = true then
          return ⟨term,ref,parsed,identity,visible,derived⟩
    none

/-- An exact named argument wins before widening to a polymorphic or
record argument in pg_catalog. Among identical effective signatures the
first schema wins. Within it, a fixed argument beats variadic expansion.
An omitted suffix can make several different declarations tie. -/
def levels (s : Snapshot) : List (List RowEntry) :=
  s.path.flatMap fun ns =>
    let here := s.declaredRows.filter (·.schema == ns)
    [here.filter (fun r => !r.expands), here.filter RowEntry.expands]

def exactRow (n : Name) (id : RelationIdentity) (e : RowEntry) : Bool :=
  decide (e.name = n ∧ e.row = id ∧ e.unary = true)

structure Choice (s : Snapshot) (n : Name) (id : RelationIdentity) where
  level : List RowEntry
  first : (levels s).find? (·.any (exactRow n id)) = some level
  entry : RowEntry
  tied : List RowEntry
  selected : level.filter (exactRow n id) = entry :: tied

theorem Choice.precedence {s n id} (c : Choice s n id) :
    ∃ before after, levels s = before ++ c.level :: after ∧
      ∀ group ∈ before, ∀ e ∈ group, ¬ (e.name = n ∧ e.row = id ∧ e.unary = true) := by
  obtain ⟨_,a,b,h,no⟩ := List.find?_eq_some_iff_append.mp c.first
  refine ⟨a,b,h,fun group hg e he hit => ?_⟩
  have yes : group.any (exactRow n id) = true := List.any_eq_true.mpr ⟨e,he,decide_eq_true hit⟩
  simpa [yes] using no group hg

theorem Choice.exhaustive {s n id} (c : Choice s n id) (e : RowEntry) :
    e ∈ c.entry :: c.tied ↔ e ∈ c.level ∧ e.name = n ∧ e.row = id ∧ e.unary = true := by
  rw [← c.selected]
  simp only [List.mem_filter, exactRow, decide_eq_true_eq]

theorem Choice.unique {s n id} (c : Choice s n id) (single : c.tied = []) {e : RowEntry}
    (member : e ∈ c.level) (name : e.name = n) (row : e.row = id) (arity : e.unary = true) :
    e = c.entry := by
  simpa [single] using (c.exhaustive e).mpr ⟨member,name,row,arity⟩

theorem Choice.deterministic {s n id} (a b : Choice s n id) :
    a.entry = b.entry ∧ a.tied = b.tied := by
  have same := Option.some.inj (a.first.symm.trans b.first)
  have hit := a.selected
  rw [same,b.selected] at hit
  exact List.cons.inj hit.symm

theorem Choice.onPath {s n id} (c : Choice s n id) {e : RowEntry}
    (member : e ∈ c.entry :: c.tied) : e.schema ∈ s.path := by
  have inside := ((c.exhaustive e).mp member).1
  obtain ⟨a,b,h,_⟩ := c.precedence
  have lev : c.level ∈ levels s := by rw [h]; simp
  obtain ⟨ns,inPath,group⟩ := List.mem_flatMap.mp lev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at group
  rcases group with h | h <;> rw [h] at inside <;>
    have eq := (List.mem_filter.mp (List.mem_filter.mp inside).1).2 <;>
    simpa [beq_iff_eq.mp eq] using inPath

def choose? (s : Snapshot) (n : Name) (id : RelationIdentity) : Option (Choice s n id) := do
  match first : (levels s).find? (·.any (exactRow n id)) with
  | none => none
  | some group =>
    match hit : group.filter (exactRow n id) with
    | [] => none
    | e :: rest => return ⟨group,first,e,rest,hit⟩

/-- In f(m) an ordinary column named m takes precedence over the range
variable. In f(m.*) the argument is the range variable itself. A schema
on f restricts routine lookup independently of the argument's source. -/
structure ExplicitCall where
  schema : Option Name
  star : Bool

structure NamedAccess extends Access where
  explicitCall : Option ExplicitCall

private def callAccess? (path : List Name) (arg : E) (asText : Bool) : Option NamedAccess := do
  let (ns,n) ← match path with
    | [n] => some (none,n)
    | [ns,n] => some (some ns,n)
    | _ => none
  guard (TableNamespace.idOK n && ns.all TableNamespace.idOK)
  match arg with
  | .column none q none => return ⟨⟨q,none,n,asText⟩,some ⟨ns,false⟩⟩
  | .pgScalar (.recordStar [q]) [] => return ⟨⟨q,none,n,asText⟩,some ⟨ns,true⟩⟩
  | .pgScalar (.recordStar [src,q]) [] => return ⟨⟨q,some src,n,asText⟩,some ⟨ns,true⟩⟩
  | _ => none

def namedAccess? (term : E) : Option NamedAccess :=
  match term with
  | .call path [arg] => callAccess? path arg false
  | .cast (.call path [arg]) t => if textCast t then callAccess? path arg true else none
  -- The parser recognizes unquoted COUNT, SUM, AVG, MIN and MAX before
  -- lookup. Only an undecorated call can bind to an ordinary function.
  | .aggregate fn arg false => callAccess? [AggregateContract.name fn] arg false
  | .cast (.aggregate fn arg false) t =>
    if textCast t then callAccess? [AggregateContract.name fn] arg true else none
  | _ => (access? term).map (⟨·,none⟩)

def NamedAccess.lookup (ref : NamedAccess) (s : Snapshot) : Snapshot :=
  match ref.explicitCall.bind ExplicitCall.schema with
  | some ns => {s with path := [ns]}
  | none => s

def NamedAccess.available (ref : NamedAccess) (r : RelationNamespace) : Bool :=
  match ref.explicitCall with
  | none => unclaimed r ref.name
  | some call => call.star || unclaimed r ref.qualifier

/-- The source proof in Composition certifies this relation's identity.
The spelling determines which column, if any, must be absent. -/
structure Named (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : NamedAccess
  relation : RelationNamespace
  id : RelationIdentity
  syntaxMatches : namedAccess? term = some ref
  source : source? scope ref.qualifier ref.schema = some relation
  physical : relation.origin = .base id
  available : ref.available relation = true
  choice : Choice (ref.lookup s) ref.name id

theorem Named.qualified {s scope ns star} (b : Named s scope)
    (spelling : b.ref.explicitCall = some ⟨some ns,star⟩) {e : RowEntry}
    (member : e ∈ b.choice.entry :: b.choice.tied) : e.schema = ns := by
  simpa [NamedAccess.lookup,spelling] using b.choice.onPath member

theorem Named.bareRow {s scope ns} (b : Named s scope)
    (spelling : b.ref.explicitCall = some ⟨ns,false⟩) :
    unclaimed b.relation b.ref.qualifier = true := by
  simpa [NamedAccess.available,spelling] using b.available

def named? (s : Snapshot) (scope : SelectContract.Scope) (term : E) :
    Option (Named s scope) := do
  guard (!s.declaredRows.isEmpty)
  match parsed : namedAccess? term with
  | none => none
  | some ref =>
    match found : source? scope ref.qualifier ref.schema with
    | none => none
    | some r =>
      match physical : r.origin with
      | .base id =>
        if available : ref.available r = true then
          return ⟨term,ref,r,id,parsed,found,physical,available,← choose? (ref.lookup s) ref.name id⟩
        none
      | _ => none

/-- Field notation gives exposed columns priority. A function call
instead checks the argument and its namespace. Qualifying the callee
with pg_catalog bypasses application overloads, even exact row matches. -/
def NamedAccess.stockAllowed (ref : NamedAccess) (s : Snapshot) (scope : SelectContract.Scope) : Bool :=
  match ref.explicitCall with
  | none => vacant s scope ref.qualifier ref.name ref.schema
  | some call => (source? scope ref.qualifier ref.schema).any fun r =>
    r.origin.isBase && ref.available r &&
      match call.schema with
      | some ns => ns == "pg_catalog"
      | none => clear s ref.name && excludesNamed s r ref.name

structure Binding (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : NamedAccess
  declaration : RowStock.Fact
  syntaxMatches : namedAccess? term = some ref
  allowed : ref.stockAllowed s scope = true
  found : RowStock.lookup ref.name = some declaration

theorem Binding.explicitSource {s scope call} (b : Binding s scope)
    (spelling : b.ref.explicitCall = some call) :
    ∃ r, source? scope b.ref.qualifier b.ref.schema = some r ∧
      r.origin.isBase = true ∧ b.ref.available r = true ∧
      (match call.schema with
       | some ns => ns = "pg_catalog"
       | none => clear s b.ref.name = true ∧ excludesNamed s r b.ref.name = true) := by
  have ok := b.allowed
  cases src : source? scope b.ref.qualifier b.ref.schema with
  | none => simp [NamedAccess.stockAllowed,spelling,src] at ok
  | some r =>
    refine ⟨r,rfl,?_⟩
    cases h : call.schema <;>
      simpa [NamedAccess.stockAllowed,spelling,src,h,and_assoc] using ok

def bind? (s : Snapshot) (scope : SelectContract.Scope) (e : E) : Option (Binding s scope) := do
  match parsed : namedAccess? e with
  | none => none
  | some ref =>
    if allowed : ref.stockAllowed s scope = true then
      match found : RowStock.lookup ref.name with
      | some fact => return ⟨e,ref,fact,parsed,allowed,found⟩
      | none => none
    else none

/-- An installed object witnesses that a qualified schema exists. A
missing namespace and a missing overload have different SQLSTATEs. -/
def applicationSchema (s : Snapshot) (ns : Name) : Bool :=
  !ns.startsWith "pg_" && ns != "information_schema" &&
    (s.tables.any (·.schema == some ns) || s.declaredRows.any (·.schema == ns) ||
      s.declaredEntries.any (·.schema == ns) || s.extended.any (·.schema == ns))

def NamedAccess.application (ref : NamedAccess) (s : Snapshot) : Bool :=
  (ref.explicitCall.bind ExplicitCall.schema).any (applicationSchema s)

/-- Qualifying the function with an application schema removes every
stock alternative. Check scalar, defaulted, variadic and nominal
declarations in just that namespace, independently of the column list. -/
def NamedAccess.excludesRoutines (ref : NamedAccess) (s : Snapshot) (r : RelationNamespace) : Bool :=
  let selected := ref.lookup s
  ref.available r && clear selected ref.name && excludesNamed selected r ref.name &&
    (ref.application s ||
      ((ref.explicitCall.bind ExplicitCall.schema).all (· == "pg_catalog") &&
       (RowStock.lookup ref.name).isNone))

/-- An unqualified call can project an exposed column when routine
lookup failed. Keep the original source column for typing, including
nullability and collation, and its position in the exposed namespace. -/
structure Projection (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : NamedAccess
  relation : RelationNamespace
  syntaxMatches : namedAccess? term = some ref
  explicitCall : ref.explicitCall.isSome = true
  unqualified : (ref.explicitCall.bind ExplicitCall.schema) = none
  source : source? scope ref.qualifier ref.schema = some relation
  noRoutine : ref.excludesRoutines s relation = true
  noCast : ref.name ≠ "record" ∧ relation.origin.base?.all (·.name != ref.name)
  first : OutputColumn × Nat
  rest : List (OutputColumn × Nat)
  selected : relation.columns.zipIdx.filter (fun c => c.1.name == ref.name) = first :: rest

def Projection.column {s scope} (p : Projection s scope) : E :=
  let c := Advanced.Expr.column (some p.ref.qualifier) p.ref.name p.ref.schema
  if p.ref.toText then .cast c (RoutineContract.storedOidType .text) else c

theorem Projection.unique {s scope} (p : Projection s scope) (single : p.rest = [])
    {c : OutputColumn × Nat} (member : c ∈ p.relation.columns.zipIdx)
    (same : c.1.name = p.ref.name) : c = p.first := by
  have h : c ∈ p.relation.columns.zipIdx.filter (fun c => c.1.name == p.ref.name) :=
    List.mem_filter.mpr ⟨member,beq_iff_eq.mpr same⟩
  simpa [p.selected,single] using h

def projection? (s : Snapshot) (scope : SelectContract.Scope) (e : E) :
    Option (Projection s scope) := do
  match parsed : namedAccess? e with
  | none => none
  | some ref =>
    if spelling : ref.explicitCall.isSome ∧ (ref.explicitCall.bind ExplicitCall.schema) = none then
      match src : source? scope ref.qualifier ref.schema with
      | none => none
      | some r =>
        if safe : ref.excludesRoutines s r ∧ ref.name ≠ "record" ∧ r.origin.base?.all (·.name != ref.name) then
          match found : r.columns.zipIdx.filter (fun c => c.1.name == ref.name) with
          | [] => none
          | first :: rest =>
            return ⟨e,ref,r,parsed,spelling.1,spelling.2,src,safe.1,safe.2,first,rest,found⟩
        else none
    else none

/-- A failed routine lookup alone does not justify 42883. PostgreSQL can
interpret f(m) as field selection or a cast to the row's own type. -/
structure Missing (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : NamedAccess
  relation : RelationNamespace
  id : RelationIdentity
  syntaxMatches : namedAccess? term = some ref
  explicitCall : ref.explicitCall.isSome = true
  source : source? scope ref.qualifier ref.schema = some relation
  physical : relation.origin = .base id
  identified : id.schema.isSome = true
  noRoutine : ref.excludesRoutines s relation = true
  noProjection : (ref.explicitCall.bind ExplicitCall.schema).isSome ∨ unclaimed relation ref.name
  noIdentity : ref.name ≠ id.name
  audited : ref.application s ∨ ref.name ∈ InitialCatalog.routineNames

theorem Missing.excludesStock {s scope} (m : Missing s scope)
    (stock : m.ref.application s = false)
    {f : RowStock.Fact} (member : f ∈ RowStock.facts) : f.name ≠ m.ref.name := by
  have absent : RowStock.lookup m.ref.name = none := by
    have h := m.noRoutine
    simp [NamedAccess.excludesRoutines,stock] at h
    exact h.2.2
  have no := List.find?_eq_none.mp absent f member
  simpa using no

def missing? (s : Snapshot) (scope : SelectContract.Scope) (e : E) : Option (Missing s scope) := do
  match parsed : namedAccess? e with
  | none => none
  | some ref =>
    if call : ref.explicitCall.isSome then
      match src : source? scope ref.qualifier ref.schema with
      | some r =>
        match physical : r.origin with
        | .base id =>
          if h : id.schema.isSome ∧ ref.excludesRoutines s r ∧
              ((ref.explicitCall.bind ExplicitCall.schema).isSome ∨ unclaimed r ref.name) ∧ ref.name ≠ id.name ∧
              (ref.application s ∨ ref.name ∈ InitialCatalog.routineNames) then
            return ⟨e,ref,r,id,parsed,call,src,physical,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
          else none
        | _ => none
      | none => none
    else none

/-- A cstring result, the row returned by any_value, and the row array
returned by array_agg have no ordinary scalar stand-in. An explicit text
cast can consume them via the stock output function. Never substitute a
different concrete OID for a bare polymorphic or pseudo-type result. -/
def result? (fact : RowStock.Fact) (asText : Bool) : Option ScalarType := do
  let scalar ← match fact.output with
    | 17 => some ScalarType.bytea
    | 20 => some .int64
    | 23 => some .int32
    | 25 => some .text
    | 114 => some .json
    | 2206 => some (.catalogAtom .regtype)
    | 3802 => some .jsonb
    | 2275 => if asText then some .text else none
    | 2283 => if asText && fact.input == 2283 then some .text else none
    | 2277 => if asText && fact.input == 2776 then some .text else none
    | _ => none
  return if asText then .text else scalar

def column (t : ScalarType) : OutputColumn := ⟨"",⟨t,true⟩,t.defaultCollation⟩

/-- PostgreSQL suppresses the ambiguous-function diagnostic in column
notation. Without a unique candidate it reports the missing field. -/
def Choice.outcome {s n id} (b : Choice s n id) (ref : NamedAccess)
    (converted := true) : Option (Except String OutputColumn) := do
  if !b.tied.isEmpty then
    return .error (if ref.explicitCall.isSome then "42725" else "42703")
  let e := b.entry
  if e.kind != .function then return .error "42809"
  if !converted then return .error "42846"
  let result ← e.result
  if ref.toText then
    guard (result.defaultCollation.all (· == .databaseDefault))
    return .ok (column .text)
  return .ok (column result)

def Named.outcome {s scope} (b : Named s scope) : Option (Except String OutputColumn) :=
  b.choice.outcome b.ref

/-- Neither a field nor a plain call has OVER or WITHIN GROUP. A regular
aggregate still has to be legal at this syntactic position. -/
def Binding.outcome {s scope} (b : Binding s scope) (inFilter : Bool) :
    Option (Except String OutputColumn) := do
  match b.declaration.kind with
  | .ordered | .hypothetical | .window => return .error "42809"
  | .aggregate => if inFilter then return .error "42803"
  | .scalar => pure ()
  return .ok (column (← result? b.declaration b.ref.toText))

theorem Binding.unique {s scope} (a b : Binding s scope) (same : a.term = b.term) :
    a.ref = b.ref ∧ a.declaration = b.declaration := by
  have eq : a.ref = b.ref := Option.some.inj (a.syntaxMatches.symm.trans (same ▸ b.syntaxMatches))
  exact ⟨eq,Option.some.inj (a.found.symm.trans (eq ▸ b.found))⟩

end SQLean.VisibleScalar.RowField
