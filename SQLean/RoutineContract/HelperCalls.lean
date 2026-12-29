import SQLean.RoutineContract.TableCalls
import SQLean.RoutineContract.StockCall

/-! Nested installed functions inside polymorphic calls. For an ordinary
table the leaf SELECT computes types, never argument values. A helper's
result OID and collation must equal the leaf's before this substitution is
used to check the outer call. A range call can instead take a zero-input
function's declared result, including an installed extension function. -/
namespace SQLean.RoutineContract.HelperCalls
open Advanced SelectContract
open Lean (Json toJson)

variable {r : Routine} {profile : Profile} {catalog : Catalog}

def publicName? : List Name → Option Name
  | [n] | ["public",n] => if exactIdentifier n then some n else none
  | _ => none

structure Signature where
  name : Name
  args : List RoutineArgument
  result : ScalarType

/-- Read the installed signature, not a claim that running the helper
succeeds. Reject output parameters, defaults and variadic expansion. -/
def signature? (source : String) : Option Signature := do
  let syntaxTree ← (PostgresGrammar.parse source).toOption
  guard (PostgresGrammar.ReductionErrors.first syntaxTree.lexical.pieces syntaxTree.grammatical.tree).isNone
  let (n,args,result) ← match ← (Advanced.parse source).toOption with
    | .routine h => do
      guard (h.schema == some "public" && h.typeColumns.isEmpty && h.writtenTypes.isEmpty && h.defaults.isEmpty)
      pure (h.name,h.arguments,h.result)
    | .routineDeclaration h => do
      guard (h.schema == some "public" && h.typeColumns.isEmpty && h.writtenTypes.isEmpty && h.defaults.isEmpty &&
        h.languages == ["c"] && h.sources.length == 1 && !h.isWindow)
      pure (h.name,h.arguments,h.result)
    | _ => none
  guard (exactIdentifier n && args.all (fun a => a.mode == .input && (routineType a.type).isSome))
  let .scalar d := result | none
  let t ← routineType d
  guard (UnknownArguments.elementTypes.contains t.unmodified)
  return ⟨n,args,t.unmodified⟩

structure Registry where
  path : List Name
  target : String
  helpers : List Signature

def document (target : String) : Json :=
  Json.mkObj [("routineRegistry",Json.mkObj [("searchPath",toJson ["public"]),
    ("definitions",toJson [target])])]

def registry? (r : Routine) (doc : Json) : Option Registry := do
  let reg ← (doc.getObjVal? "routineRegistry").toOption
  guard ((← reg.getObj?.toOption).toList.all (fun f => ["searchPath","definitions"].contains f.1))
  let path ← (reg.getObjValAs? (List Name) "searchPath").toOption
  guard (path == ["public"] || path == ["public","pg_catalog"])
  let defs ← (reg.getObjValAs? (List String) "definitions").toOption
  let ([target],rest) := defs.partition (fun s => (SearchPath.registration? r (document s)).isSome) | none
  let helpers ← rest.mapM signature?
  guard (helpers.all (fun h => h.name != r.name && !InitialCatalog.routineNames.contains h.name &&
    !InitialCatalog.catalogNames.contains h.name) && (helpers.map (·.name)).Nodup)
  return ⟨path,target,helpers⟩

structure Lookup (reg : Registry) (name : Name) where
  stock : name ∉ InitialCatalog.routineNames
  noType : name ∉ InitialCatalog.catalogNames
  helper : Option Signature
  exact : helper = reg.helpers.find? (fun h => h.name == name)

variable {reg : Registry} {name : Name}

def lookup? (reg : Registry) (n : Name) : Option (Lookup reg n) :=
  if ok : n ∉ InitialCatalog.routineNames ∧ n ∉ InitialCatalog.catalogNames then
    some ⟨ok.1,ok.2,_,rfl⟩
  else none

theorem Lookup.unique (a b : Lookup reg name) : a.helper = b.helper :=
  a.exact.trans b.exact.symm

theorem Lookup.missing (a : Lookup reg name) (miss : a.helper = none) :
    ∀ h ∈ reg.helpers, h.name ≠ name := by
  rw [a.exact] at miss
  simpa [List.find?_eq_none] using miss

structure TablePlan where
  plan : TableCalls.Plan
  helper : Name
  positions : List Nat

/-- Peel only direct, unary helper calls with a common name. All other
arguments and projections still obey the ordinary table caller grammar. -/
def tablePlan? (r : Routine) (q : Advanced.Query) : Option TablePlan := do
  guard (r.result matches .scalar _)
  let .select s := q.body | none
  let some (.expression (.call path args) _) := s.items.find?
    (fun x => x matches .expression (.call ..) _) | none
  let name ← args.findSome? fun
    | .call ns [_] => publicName? ns
    | _ => none
  guard (name != r.name)
  let pairs ← args.mapM fun e => do
    match e with
    | .call ns [arg] =>
      guard (publicName? ns == some name)
      return (arg,true)
    | _ => return (e,false)
  let items := s.items.map fun
    | .expression (.call ..) label => .expression (.call path (pairs.map Prod.fst)) label
    | other => other
  let plan ← TableCalls.plan? r {q with body := .select {s with items}}
  return ⟨plan,name,(pairs.zipIdx.filter (·.1.2)).map Prod.snd⟩

variable {p : TablePlan} {row : TableCalls.Row profile catalog p.plan}

def marked (p : TablePlan) (row : TableCalls.Row profile catalog p.plan) : List ScalarType :=
  p.positions.filterMap fun i => row.types[i]?

structure SameType (a : RoutineArgument) (t : ScalarType) (p : TablePlan)
    (row : TableCalls.Row profile catalog p.plan) : Prop where
  declared : routineType a.type = some t
  total : (marked p row).length = p.positions.length
  matchesAll : ∀ x ∈ marked p row, x = t

theorem SameType.preserves {p : TablePlan} {row : TableCalls.Row profile catalog p.plan}
    {a : RoutineArgument} {t : ScalarType} (proof : SameType a t p row)
    (i : Nat) (used : i ∈ p.positions) :
    row.types[i]? = some t ∧ routineType a.type = row.types[i]? := by
  have total := proof.total
  unfold marked at total
  have atIndex : row.types[i]?.isSome := List.filterMap_length_eq_length.mp total i used
  obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp atIndex
  have eq := proof.matchesAll x (List.mem_filterMap.mpr ⟨i,used,found⟩)
  rw [found,eq]
  exact ⟨rfl,proof.declared⟩

inductive TableDecision (p : TablePlan) (row : TableCalls.Row profile catalog p.plan)
    (r : Routine) (look : Lookup reg p.helper) where
  | missing (miss : look.helper = none)
  | mismatch (h : Signature) (seen : look.helper = some h) (arg : RoutineArgument) (arity : h.args = [arg])
      (x : ScalarType) (used : x ∈ marked p row) (bad : ¬ UnknownArguments.FitsFixed arg (some x))
  | bound (h : Signature) (seen : look.helper = some h) (arg : RoutineArgument) (arity : h.args = [arg])
      (same : SameType arg h.result p row) (outer : TableCalls.Outcome r row)

def tableDecision? (p : TablePlan) (row : TableCalls.Row profile catalog p.plan)
    (r : Routine) (look : Lookup reg p.helper) : Option (TableDecision p row r look) := do
  match seen : look.helper with
  | none => return .missing seen
  | some h =>
    match arity : h.args with
    | [a] =>
      match found : (marked p row).find? (fun t => UnknownArguments.fixedConflict a (some t)) with
      | some x =>
        return .mismatch h seen a arity x (List.mem_of_find?_eq_some found)
          (UnknownArguments.fixed_refutes (List.find?_some (p := fun t => UnknownArguments.fixedConflict a (some t)) found))
      | none => pure ()
      if fit : routineType a.type = some h.result ∧ (marked p row).length = p.positions.length ∧
          (marked p row).all (fun x => decide (x = h.result)) = true then
        let same : SameType a h.result p row := ⟨fit.1,fit.2.1,
          fun x m => of_decide_eq_true (List.all_eq_true.mp fit.2.2 x m)⟩
        return .bound h seen a arity same (← TableCalls.evaluate? r row)
      none
    | _ => none

structure RangePlan where
  helper : Name
  qualified : Bool
  order : List Advanced.OrderBy

def rangePlan? (r : Routine) (q : Advanced.Query) : Option RangePlan := do
  let .select s := q.body | none
  let some (.rangeFunction (.call ns [.call helper []]) none [] false false) := s.source | none
  let name ← publicName? helper
  guard (name != r.name && publicName? ns == some r.name &&
     q == {body := .select {items := [.all],source := s.source},orderBy := q.orderBy})
  let [a] := inputArgs r | none
  let .setOf t := r.result | none
  guard (polyType? a.type == some ⟨false,.array⟩ && polyType? t == some ⟨false,.element⟩)
  return ⟨name,ns == ["public",r.name],q.orderBy⟩

/-- A public anyarray signature hides the matching stock unnest
overload only when public precedes pg_catalog. The other two candidates
accept tsvector and anymultirange, not arrays. -/
inductive Visible (r : Routine) (reg : Registry) (p : RangePlan) : Prop where
  | qualified (written : p.qualified = true)
  | ordinary (distinct : r.name ∉ InitialCatalog.routineNames)
  | hides (first : reg.path = ["public","pg_catalog"])
      (inventory : StockCall.stock? r = some [⟨"pg_catalog","unnest",[2277]⟩,
        ⟨"pg_catalog","unnest",[3614]⟩,⟨"pg_catalog","unnest",[4537]⟩])

def visible? (r : Routine) (reg : Registry) (p : RangePlan) : Option (PLift (Visible r reg p)) := do
  if written : p.qualified then return ⟨.qualified written⟩
  if unique : r.name ∉ InitialCatalog.routineNames then return ⟨.ordinary unique⟩
  if fit : reg.path = ["public","pg_catalog"] ∧
      StockCall.stock? r = some [⟨"pg_catalog","unnest",[2277]⟩,
        ⟨"pg_catalog","unnest",[3614]⟩,⟨"pg_catalog","unnest",[4537]⟩] then
    return ⟨.hides fit.1 fit.2⟩
  none

structure Element (r : Routine) (h : Signature) where
  array : h.result.isArray = true
  concrete : Routine
  invoked : invocationRoutine r (some [h.result]) (arrayPolymorphic r) = .ok concrete
  column : OutputColumn
  declared : DeclaredRange.result? concrete = some [column]
  correct : column.type.base = h.result.arrayElement

theorem Element.unique (a b : Element r h) : a.column = b.column := by
  have defn := Except.ok.inj (a.invoked.symm.trans b.invoked)
  have col := a.declared
  rw [defn,b.declared] at col
  simpa using col.symm

inductive RangeDecision (profile : Profile) (catalog : Catalog) (r : Routine)
    (p : RangePlan) (look : Lookup reg p.helper) where
  | missing (miss : look.helper = none)
  | ordering (h : Signature) (seen : look.helper = some h) (arity : h.args = [])
      (elem : Element r h) (code : String)
      (bad : TableCalls.order? [elem.column] p.order = some (.error code))
  | valid (h : Signature) (seen : look.helper = some h) (arity : h.args = [])
      (elem : Element r h) (keys : List Nat)
      (sorted : TableCalls.order? [elem.column] p.order = some (.ok keys))
      (body : Certificate profile catalog r (TableCalls.caller [h.result]))

def rangeDecision? (profile : Profile) (catalog : Catalog) (r : Routine) (p : RangePlan)
    (look : Lookup reg p.helper) : Option (RangeDecision profile catalog r p look) := do
  match seen : look.helper with
  | none => return .missing seen
  | some h =>
    if ok : h.args = [] ∧ h.result.isArray = true then
      match invoked : invocationRoutine r (some [h.result]) (arrayPolymorphic r) with
      | .ok concrete =>
        match decl : DeclaredRange.result? concrete with
        | some [column] =>
          if eq : column.type.base = h.result.arrayElement then
            let elem : Element r h := ⟨ok.2,concrete,invoked,column,decl,eq⟩
            match sorted : TableCalls.order? [column] p.order with
            | some (.error code) => return .ordering h seen ok.1 elem code sorted
            | some (.ok keys) =>
              let proof ← (RoutineContract.check profile catalog r 1024 (TableCalls.caller [h.result])).toOption
              return .valid h seen ok.1 elem keys sorted proof.down
            | none => none
          none
        | _ => none
      | _ => none
    none

inductive Decision (profile : Profile) (catalog : Catalog) (r : Routine) (reg : Registry)
    (q : Advanced.Query) where
  | table (distinct : r.name ∉ InitialCatalog.routineNames)
      (p : TablePlan) (shape : tablePlan? r q = some p)
      (row : TableCalls.Row profile catalog p.plan) (look : Lookup reg p.helper)
      (out : TableDecision p row r look)
  | range (p : RangePlan) (shape : rangePlan? r q = some p) (selected : Visible r reg p)
      (look : Lookup reg p.helper) (out : RangeDecision profile catalog r p look)

def decide? (profile : Profile) (catalog : Catalog) (r : Routine) (reg : Registry)
    (q : Advanced.Query) : Option (Decision profile catalog r reg q) := do
  match shape : tablePlan? r q with
  | some p =>
    if unique : r.name ∉ InitialCatalog.routineNames then
      guard (catalog.all (·.name != p.helper))
      let row ← TableCalls.row? profile catalog p.plan
      let look ← lookup? reg p.helper
      return .table unique p shape row look (← tableDecision? p row r look)
    none
  | none =>
    match range : rangePlan? r q with
    | some p =>
      let selected ← visible? r reg p
      let look ← lookup? reg p.helper
      return .range p range selected.down look (← rangeDecision? profile catalog r p look)
    | none => none

structure Checked (profile : Profile) (catalog : Catalog) (r : Routine) (doc : Json) (source : String) where
  reg : Registry
  supplied : registry? r doc = some reg
  target : SearchPath.Registration r (document reg.target)
  original : PostgresGrammar.Parsed source
  raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none
  query : Advanced.Query
  parsed : Advanced.parse source = .ok (.query query)
  decision : Decision profile catalog r reg query

def check? (profile : Profile) (catalog : Catalog) (r : Routine) (doc : Json) (source : String) :
    Option (Checked profile catalog r doc source) := do
  let fields ← doc.getObj?.toOption
  guard (fields.toList.all (fun f => ["tables","collations","routineRegistry","routineNamedCall"].contains f.1) &&
    fields.contains "tables" && fields.get? "routineNamedCall" == some (toJson source) &&
    r.body.sql?.isSome && !anonymousSqlRecord r && (outputArgs r).isEmpty && r.defaults.isEmpty &&
    !PositionalArguments.variadic r && hasPolySignature r && polyResultDeducible r && exactIdentifier r.name &&
    catalog.all (·.name != r.name))
  match parsed : Advanced.parse source with
  | .ok (.query q) =>
    guard ((tablePlan? r q).isSome || (rangePlan? r q).isSome)
    match supplied : registry? r doc with
    | some reg =>
      let target ← SearchPath.registration? r (document reg.target)
      let original ← (PostgresGrammar.parse source).toOption
      if raw : PostgresGrammar.ReductionErrors.first original.lexical.pieces original.grammatical.tree = none then
        return ⟨reg,supplied,target,original,raw,q,parsed,← decide? profile catalog r reg q⟩
      none
    | _ => none
  | _ => none

def Decision.issue : Decision profile catalog r reg q → Option String
  | .table _ _ _ _ _ (.bound _ _ _ _ _ outer) => outer.issue
  | .range _ _ _ _ (.valid ..) => none
  | .range _ _ _ _ (.ordering _ _ _ _ code _) => some code
  | _ => some "42883"

/-- A successful report supplies both the installed helper that was
selected and a body derivation for an actual argument vector. -/
theorem Decision.accepted (d : Decision profile catalog r reg q) (ok : d.issue = none) :
    ∃ h ∈ reg.helpers, ∃ ts, Certificate profile catalog r (TableCalls.caller ts) := by
  cases d with
  | table _ _ _ row look out =>
    cases out with
    | bound h seen _ _ _ outer =>
      rw [look.exact] at seen
      exact ⟨h,List.mem_of_find?_eq_some seen,_,(outer.accepted ok).1⟩
    | _ => simp [issue] at ok
  | range _ _ _ look out =>
    cases out with
    | valid h seen _ _ _ _ body =>
      rw [look.exact] at seen
      exact ⟨h,List.mem_of_find?_eq_some seen,_,body⟩
    | _ => simp [issue] at ok

def Decision.fields : Decision profile catalog r reg q → List (String × Json)
  | .table _ p _ row _ out =>
    [("kind",toJson "table"),("helper",toJson p.helper),("table",toJson p.plan.table),
      ("positions",toJson (p.positions.map (· + 1)))] ++
      match out with
      | .missing _ => [("stage",toJson "helper-lookup")]
      | .mismatch _ _ _ _ x _ _ => [("stage",toJson "helper-type"),("actual",toJson (UnknownArguments.label x))]
      | .bound h _ _ _ _ outer =>
        [("returnType",toJson (UnknownArguments.label h.result)),
          ("arguments",toJson (row.types.map UnknownArguments.label))] ++ outer.fields
  | .range p _ _ _ out =>
    [("kind",toJson "range"),("helper",toJson p.helper),("positions",toJson [1])] ++
      match out with
      | .missing _ => [("stage",toJson "helper-lookup")]
      | .ordering .. => [("stage",toJson "order")]
      | .valid h _ _ elem keys _ _ =>
        [("stage",toJson "body"),("sortPositions",toJson keys),
          ("returnType",toJson (UnknownArguments.label h.result)),
          ("columns",toJson [TableCalls.column elem.column])]

def Checked.report (c : Checked profile catalog r doc source) : Json :=
  Json.mkObj ([("schema",toJson "public"),("name",toJson r.name),
    ("searchPath",toJson c.reg.path)] ++ c.decision.fields)

def conditions := [
  "The registry supplies the installed public target and all competing public helper signatures. The effective path includes stock pg_catalog, implicitly first unless explicitly listed.",
  "Assume ordinary public tables, sufficient privileges, stock casts and operators, no hooks, no temporary objects and no unlisted types. The result covers static binding and the specialized SQL body. Helper execution, inlining, notices, input values and effects remain external."]

end SQLean.RoutineContract.HelperCalls
