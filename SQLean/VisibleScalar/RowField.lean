import SQLean.VisibleScalar.Checker
import SQLean.VisibleScalar.RowStock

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
    let here := s.rows.filter (·.schema == ns)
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

def choose? (s : Snapshot) (n : Name) (id : RelationIdentity) : Option (Choice s n id) := do
  match first : (levels s).find? (·.any (exactRow n id)) with
  | none => none
  | some group =>
    match hit : group.filter (exactRow n id) with
    | [] => none
    | e :: rest => return ⟨group,first,e,rest,hit⟩

/-- The source proof in Composition certifies this relation's identity.
Renaming columns only changes which field names are unclaimed. -/
structure Named (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : Access
  relation : RelationNamespace
  id : RelationIdentity
  syntaxMatches : access? term = some ref
  source : source? scope ref.qualifier ref.schema = some relation
  physical : relation.origin = .base id
  absent : unclaimed relation ref.name = true
  choice : Choice s ref.name id

def named? (s : Snapshot) (scope : SelectContract.Scope) (term : E) :
    Option (Named s scope) := do
  guard (!s.rows.isEmpty)
  match parsed : access? term with
  | none => none
  | some ref =>
    match found : source? scope ref.qualifier ref.schema with
    | none => none
    | some r =>
      match physical : r.origin with
      | .base id =>
        if absent : unclaimed r ref.name = true then
          return ⟨term,ref,r,id,parsed,found,physical,absent,← choose? s ref.name id⟩
        none
      | _ => none

structure Binding (s : Snapshot) (scope : SelectContract.Scope) where
  term : E
  ref : Access
  declaration : RowStock.Fact
  syntaxMatches : access? term = some ref
  absent : vacant s scope ref.qualifier ref.name ref.schema = true
  found : RowStock.lookup ref.name = some declaration

def bind? (s : Snapshot) (scope : SelectContract.Scope) (e : E) : Option (Binding s scope) := do
  match parsed : access? e with
  | none => none
  | some ref =>
    if absent : vacant s scope ref.qualifier ref.name ref.schema = true then
      match found : RowStock.lookup ref.name with
      | some fact => return ⟨e,ref,fact,parsed,absent,found⟩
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
def Named.outcome {s scope} (b : Named s scope) : Option (Except String OutputColumn) := do
  if !b.choice.tied.isEmpty then return .error "42703"
  let e := b.choice.entry
  if e.kind != .function then return .error "42809"
  let result ← e.result
  if b.ref.toText then
    guard (result.defaultCollation.all (· == .databaseDefault))
    return .ok (column .text)
  return .ok (column result)

/-- A column reference has no OVER or WITHIN GROUP syntax. A regular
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
