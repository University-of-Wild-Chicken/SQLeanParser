import SQLean.RoutineContract.Spec
import SQLean.NominalContract.Spec

/-! PostgreSQL 16 base-relation system attributes in a supplied ordinary
table snapshot. Their negative attribute numbers are not extra positions in
the exposed row. In particular, star expansion and NATURAL/USING see the
original output only. -/
namespace SQLean.SystemAttributeContract
open Advanced SelectContract

inductive Native where
  | tid | oid | xid | cid
  deriving Repr, BEq, DecidableEq

def Native.name : Native → Name
  | .tid => "tid" | .oid => "oid" | .xid => "xid" | .cid => "cid"

def Native.oidNumber : Native → Nat
  | .tid => 27 | .oid => 26 | .xid => 28 | .cid => 29

def attribute? : Name → Option Native
  | "ctid" => some .tid
  | "xmin" | "xmax" => some .xid
  | "cmin" | "cmax" => some .cid
  | "tableoid" => some .oid
  | _ => none

def ordinary (cat : Catalog) : Bool :=
  !cat.isEmpty && cat.all fun t =>
    t.columns.length ≤ 1600 && NominalContract.nameOK t.name && t.schema.all (fun s =>
      NominalContract.nameOK s && !s.startsWith "pg_" && s != "information_schema") &&
    t.columns.all (fun c => NominalContract.nameOK c.name && (attribute? c.name).isNone)

inductive Field where
  | regular (column : OutputColumn)
  | composite (schema table label : Name) (nullable : Bool)
  | system (table : RelationIdentity) (label : Name) (attr : Name) (type : Native) (nullable : Bool)

def physical : Field → Bool
  | .system .. | .composite .. => true
  | _ => false

/-- A table alias can give a regular column the same label. PostgreSQL
tries ordinary fields first, even for a qualified attribute. The physical
namespace retains its join null-extension bit. -/
def hiddenField? (scope : SelectContract.Scope) (item : Advanced.SelectItem) : Option Field := do
  let .expression (.column alias key schema) output := item | none
  let t ← attribute? key
  guard (output.all NominalContract.nameOK)
  let candidates ← match alias, schema with
    | none, none => pure scope.relations
    | some q, ns => pure (scope.matchingRelations q ns)
    | _,_ => none
  let [rel] := candidates | none
  let .base identity := rel.origin | none
  guard (rel.visible && !rel.columns.any (·.name == key))
  return .system identity (output.getD key) key t rel.nullable

/-- A bare relation name is considered only after all ordinary columns
and implicit system attributes. Its physical namespace, never a column
alias, supplies the nominal composite identity. Legacy inputs without an
explicit schema lack this identity. -/
def wholeRow? (scope : SelectContract.Scope) (item : Advanced.SelectItem) : Option Field :=
  match item with
  | .expression (.column none n none) alias =>
    if (attribute? n).isNone && !scope.output.any (·.name == n) &&
        alias.all NominalContract.nameOK then
      match scope.matchingRelations n with
      | [rel] => match rel.origin with
        | .base ⟨some ns,table⟩ => some (.composite ns table (alias.getD n) rel.nullable)
        | _ => none
      | _ => none
    else none
  | _ => none

def resolve? (scope : SelectContract.Scope) (item : Advanced.SelectItem) : Option Field :=
  (hiddenField? scope item).orElse (fun _ => wholeRow? scope item)

theorem ordinary_field_precedes {scope : SelectContract.Scope} (matched : scope.output.any (·.name == n) = true) :
    wholeRow? (scope : SelectContract.Scope) (.expression (.column none n) alias) = none := by
  simp [wholeRow?,matched]

theorem composite_origin {scope : SelectContract.Scope}
    (h : wholeRow? scope (.expression (.column none n) alias) = some (.composite ns table label nullable)) :
    ∃ rel, scope.matchingRelations n = [rel] ∧ rel.origin = .base ⟨some ns,table⟩ ∧ rel.nullable = nullable := by
  simp only [wholeRow?] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.some.injEq, Field.composite.injEq] at h
  obtain ⟨rfl,rfl,_,rfl⟩ := h
  exact ⟨_,by assumption,by assumption,rfl⟩

def namesBounded (scope : SelectContract.Scope) : Bool :=
  scope.relations.all fun r => (!r.visible || NominalContract.nameOK r.name) &&
    r.columns.all (fun c => NominalContract.nameOK c.name)

/-- Only top-level tables contribute implicit attributes. An explicit
join contributes its result columns, while each FROM list item contributes
a separate column namespace. A renamed table column may mask a physical
attribute on that same table, so leave such lists to a more detailed rule. -/
def exposed : Advanced.From → Option (List Name)
  | .table n alias [] _ => some [alias.getD n]
  | .join .cross left right .comma => do return (← exposed left) ++ (← exposed right)
  | .join .. | .derived .. | .derivedAnonymous ..
  | .decorated _ (.alias ..) _ | .decorated _ (.usingAlias _) _ => some []
  | _ => none

theorem exposed_list (hl : exposed l = some a) (hr : exposed r = some b) :
    exposed (.join .cross l r .comma) = some (a ++ b) := by
  simp [exposed,hl,hr]

theorem exposed_cross : exposed (.join .cross l r .none) = some [] := by
  simp [exposed]

inductive Lookup where
  | missing
  | ambiguous
  | table (alias : Name)
  | ordinary (column : OutputColumn)

/-- PostgreSQL checks each input for an ordinary or implicit attribute
before considering a whole-row name. Visible output columns can conflict
with implicit system attributes from a different list item. -/
def lookup? (scope : SelectContract.Scope) (bare : List Name) (n : Name) : Option Lookup := do
  let _ ← attribute? n
  match bare, scope.output.filter (·.name == n) with
  | [], [] =>
    guard ((scope.matchingRelations n).isEmpty)
    return .missing
  | [alias], [] => return .table alias
  | [], [col] => return .ordinary col
  | _,_ => return .ambiguous

theorem ambiguous_tables (attr : attribute? n = some t) :
    lookup? sc (a :: b :: more) n = some .ambiguous := by
  simp [lookup?,attr]

def first? (s : Advanced.Select) (scope : SelectContract.Scope) : Option Lookup := do
  let some source@(.join ..) := s.source | none
  let .expression (.column none n none) _ :: _ := s.items | none
  lookup? scope (← exposed source) n

def single? (s : Advanced.Select) (scope : SelectContract.Scope) : Option Field := do
  let [.expression (.column none n none) label] := s.items | none
  guard (label.all NominalContract.nameOK && s.whereClause.isNone)
  match ← first? s scope with
  | .table alias =>
    hiddenField? scope (.expression (.column (some alias) n none) label)
  | .ordinary col =>
    return .regular {col with name := label.getD n}
  | _ => none

def plain? (q : Advanced.Query) : Option Advanced.Select := do
  let .select s := q.body | none
  guard (q.ctes.isEmpty && !q.recursive && q.orderBy.isEmpty && q.limit.isNone &&
    q.offset.isNone && q.locking.isEmpty && s.groupBy.isEmpty && s.having.isNone &&
    s.distinctOn.isEmpty && !s.distinct)
  return s

inductive Projection (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv) (scope : SelectContract.Scope) :
    List Advanced.SelectItem → List Field → List Parameter → Prop where
  | nil : Projection p cat params scope [] [] []
  | system (bound : resolve? scope item = some col)
      (tail : Projection p cat params scope rest cols uses) :
      Projection p cat params scope (item :: rest) (col :: cols) uses
  | regular (head : ItemsValidCore (QueryValid p cat params) p params [] scope [item] out uses)
      (tail : Projection p cat params scope rest cols remaining) :
      Projection p cat params scope (item :: rest) (out.map Field.regular ++ cols) (uses ++ remaining)

/-- The parser attaches an alias outside ONLY or an explicit inheritance
star. Both refer to the same table descriptor. Carry the alias and its
positional column names to the input of SourceValid.inheritance. Do not
distribute an alias over a join, a subquery or a sampling clause. -/
def sourceWithAlias : Option Advanced.From → Option Advanced.From
  | some (.decorated (.decorated (.table n none [] ns) (.inheritance only) []) (.alias a names) []) =>
    some (.decorated (.table n (some a) names ns) (.inheritance only) [])
  | other => other

structure Context (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) (s : Advanced.Select) (scope : SelectContract.Scope) (src : List Parameter) : Prop where
  wellFormed : WellFormedEnvironment cat params
  collations : CollationEnvironment p cat
  supported : SupportedEnvironment cat params
  tables : ordinary cat = true
  plain : plain? q = some s
  source : SourceValid p cat params [] (sourceWithAlias s.source) scope src
  exactNames : namesBounded scope = true

inductive Outcome where
  | typed (fields : List Field)
  | hidden
  | ambiguous
  | single (field : Field)
  | predicate (state : String)

inductive PredicateFailure (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (scope : SelectContract.Scope) : Advanced.Expr → List Parameter → String → Prop where
  | conversion (typed : ExprValidCore (QueryValid p cat params) params [] scope expr type uses)
      (derived : ExprCollationValidCore (QueryValid p cat params) p params [] scope expr type derivation)
      (failure : booleanOperand (functionStringLiteral expr) type = .refused state) :
      PredicateFailure p cat params scope expr uses state
  | parameter (positive : 0 < n) (bounded : n ≤ 2147483647)
      (absent : params.any (·.index == n) = false) :
      PredicateFailure p cat params scope (.parameter (.numbered n)) [.numbered n] "42P02"

inductive Judgment (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (q : Advanced.Query) : Outcome → List Parameter → Prop where
  | valid (ctx : Context p cat params q s scope src)
      (projection : Projection p cat params scope s.items out uses)
      (projected : out.any physical = true) (width : out.length ≤ 1664)
      (predicate : PredicateValidCore (QueryValid p cat params) p params [] scope s.whereClause pred)
      (ordered : ParameterOrder (uses ++ src ++ pred)) : Judgment p cat params q (.typed out) (uses ++ src ++ pred)
  | missing (ctx : Context p cat params q s scope src)
      (first : first? s scope = some .missing) : Judgment p cat params q .hidden src
  | ambiguous (ctx : Context p cat params q s scope src)
      (first : first? s scope = some .ambiguous) : Judgment p cat params q .ambiguous src
  | single (ctx : Context p cat params q s scope src)
      (bound : single? s scope = some col)
      (ordered : ParameterOrder src) : Judgment p cat params q (.single col) src

  | predicate (ctx : Context p cat params q s scope src)
      (projection : Projection p cat params scope s.items out uses)
      (projected : out.any physical = true) (width : out.length ≤ 1664)
      (clause : s.whereClause = some expr)
      (failure : PredicateFailure p cat params scope expr pred state)
      (ordered : ParameterOrder (uses ++ src ++ pred)) :
      Judgment p cat params q (.predicate state) (uses ++ src ++ pred)

theorem physical_projected (h : Judgment p cat params q (.typed out) parameters) :
    out.any physical = true ∧ out.length ≤ 1664 := by
  cases h with
  | valid _ _ supported width => exact ⟨supported,width⟩

/-- SQL functions in the ordinary built-in search path. The four native
identities are distinguished even when their Datum representation agrees.
Only oid has stock assignment casts to both int4 and int8. All four have
output routines and can be assigned to text by I/O conversion. -/
inductive Target where
  | discard | attributeType (type : Native) | text | integer | boolean
  | row (schema table : Name) (width : Nat)
  deriving BEq, DecidableEq

def target? (cat : Catalog) : RoutineResult → Option Target
  | .voidFunction => some .discard
  | .setOf ⟨t,[]⟩ | .scalar ⟨t,[]⟩ => match t.inStockCatalog with
    | .text => some .text
    | .bool => some .boolean
    | .int | .bigInt => some .integer
    | .named ns n => do
      if let some schema := ns then
        if schema != "pg_catalog" then
          let [table] := cat.filter (fun t => t.identity == ⟨ns,n⟩) | none
          return .row schema n table.columns.length
      else
        guard (!cat.any (fun t => t.exposeUnqualified && t.name == n))
      let t ← [Native.tid,.oid,.xid,.cid].find? (·.name == n)
      return .attributeType t
    | _ => none
  | _ => none

def assignable : Target → Native → Bool
  | .discard, _ | .text, _ => true
  | .integer, t => t == .oid
  | .boolean, _ => false
  | .attributeType s, t => s == t
  | .row .., _ => false

/-- A single composite of the declared identity is returned as a whole.
A different composite can instead be the input to a one-column tuple
conversion. Leave that branch and positional row coercions open. -/
def fits? (target : Target) (out : List Field) : Option Bool :=
  match target, out with
  | .discard, _ => some true
  | .row ns name width, [.composite s n ..] =>
    if (ns,name) == (s,n) then some true else if width != 1 then some false else none
  | .row _ _ width, _ => if out.length != width then some false else none
  | _, [.system _ _ _ t _] => some (assignable target t)
  | _, [.composite ..] => some (target == .text)
  | _, _ => some false

def ordinaryInput (t : DataType) : Bool :=
  t.modifiers.isEmpty && [.int,.smallInt,.bigInt,.bool,.text].contains t.name.inStockCatalog

/-- All arguments are simple IN parameters with their original numbered
positions. Named references are fallbacks after physical table lookup.
The independent target judgment replaces the ordinary scalar return-type
test for native attributes and named composites. -/
def function? (cat : Catalog) (r : Routine) : Option (Advanced.Query × Target) := do
  guard (r.properties.isEmpty && r.defaults.isEmpty && !r.replace &&
    r.arguments.all (fun a => a.mode == .input && ordinaryInput a.type) &&
    RoutineContract.headerSupportedWith r (fun _ => false) true)
  let q ← match r.body.sql? with
    | some (.atomic [.ordinary (.query q)] none) | some (.quoted [.ordinary (.query q)]) => pure q
    | _ => none
  let target ← target? cat r.result
  return (q,target)

/-- A JOIN can hide the table's system attribute. In a SQL body,
a same-named parameter can then bind the unqualified spelling. Require
the complete remaining projection and result check in that case. -/
def fallback? (r : Routine) (q : Advanced.Query) : Option (Option String) := do
  let s ← plain? q
  let .expression (.column none n none) alias :: tail := s.items | none
  match r.arguments.filter (·.name == some n) with
  | [] => return some "42703"
  | [a] =>
    guard (tail.isEmpty && s.whereClause.isNone && alias.all NominalContract.nameOK)
    match r.result with
    | .voidFunction => return none
    | .scalar t | .setOf t =>
      guard (ordinaryInput t)
      let x ← RoutineContract.routineType a.type
      let y ← RoutineContract.routineType t
      return if RoutineContract.sqlResultAssignable x y then none else some "42P13"
    | _ => none
  | _ => none

inductive SQLBody (p : Profile) (cat : Catalog) (r : Routine) : Option String → Prop where
  | typed (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q (.typed out) uses)
      (numbered : RoutineContract.nativeUses uses = true)
      (fit : fits? t out = some true) : SQLBody p cat r none
  | result (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q (.typed out) uses)
      (numbered : RoutineContract.nativeUses uses = true)
      (fit : fits? t out = some false) : SQLBody p cat r (some "42P13")
  | ambiguous (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q .ambiguous uses)
      (numbered : RoutineContract.nativeUses uses = true) : SQLBody p cat r (some "42702")
  | single (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q (.single field) uses)
      (numbered : RoutineContract.nativeUses uses = true)
      (system : physical field = true) (fit : fits? t [field] = some ok) :
      SQLBody p cat r (if ok then none else some "42P13")
  | fallback (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q .hidden uses)
      (numbered : RoutineContract.nativeUses uses = true)
      (lookup : fallback? r q = some result) : SQLBody p cat r result

  | predicate (form : function? cat r = some (q,t))
      (query : Judgment p cat (RoutineContract.parameters r) q (.predicate state) uses)
      (numbered : RoutineContract.nativeUses uses = true) : SQLBody p cat r (some state)

end SQLean.SystemAttributeContract
