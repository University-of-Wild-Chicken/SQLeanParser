import SQLean.SuppliedIdentityPlan

/-! Query descriptors for a visible PL/pgSQL function with a parallel
safety declaration. The attribute describes where the function can run.
The signature, statement body and actual argument establish its type. -/
namespace SQLean.SuppliedParallelCall
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-parallel-int4-call-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The installed public function matches the supplied PL/pgSQL declaration and body. The ordinary public table, column types and privileges are as supplied, without temporary shadowing or concurrent changes.",
  "The caller can read the table and execute the function. Stock operators and aggregates apply. Integer overflow, execution effects, physical plans and worker choice are external."]

abbrev E := Advanced.Expr
abbrev Q := Advanced.Query

/-- The PL/pgSQL formal is distinct from the implicit FOUND variable. -/
inductive Formal (name : Option Name) : E → Prop where
  | positional : Formal name (.parameter (.numbered 1))
  | named (bound : name = some n) (ordinary : n ≠ "found" ∧ n.startsWith "$" = false) :
      Formal name (.column none n none)

private def formal? (name : Option Name) : (e : E) → Option (PLift (Formal name e))
  | .parameter (.numbered 1) => some ⟨.positional⟩
  | .column none n none =>
    if h : name = some n ∧ n ≠ "found" ∧ n.startsWith "$" = false then
      some ⟨.named h.1 h.2⟩
    else none
  | _ => none

def applyOffset (arg : E) : Option Nat → E
  | none => arg
  | some n => .binary .add arg (.literal (.int n))

structure Definition (r : Routine) where
  parameter : Option Name
  input : r.arguments = [⟨parameter,⟨.int,[]⟩,.input⟩]
  result : r.result = .scalar ⟨.int,[]⟩
  safety : Name
  properties : r.properties = [.parallelSafety safety]
  reference : E
  bound : Formal parameter reference
  addend : Option Nat
  bounded : addend.all (· ≤ 2147483647) = true
  program : r.body = .plpgsql (.returnValue (applyOffset reference addend) .done)

def definition? (r : Routine) : Option (Definition r) := do
  guard (r.schema == some "public" && r.defaults.isEmpty && r.writtenTypes.isEmpty &&
    r.typeColumns.isEmpty && r.arguments.all (fun a => a.name.all fun n =>
      n != "found" && !n.startsWith "$"))
  match input : r.arguments, result : r.result, properties : r.properties, body : r.body with
  | [⟨p,⟨.int,[]⟩,.input⟩], .scalar ⟨.int,[]⟩, [.parallelSafety safety],
      .plpgsql (.returnValue e .done) =>
    guard (["safe","restricted","unsafe"].contains safety)
    match shape : e with
    | .binary .add a (.literal (.int n)) =>
      let ref ← formal? p a
      if ok : (some n).all (· ≤ 2147483647) = true then
        return ⟨p,input,result,safety,properties,a,ref.down,some n,ok,by rw [body,shape]; rfl⟩
      none
    | _ =>
      let ref ← formal? p e
      return ⟨p,input,result,safety,properties,e,ref.down,none,rfl,body⟩
  | _,_,_,_ => none

inductive Kind where
  | projection | distinct | groupedSum
  deriving DecidableEq

def Kind.label : Kind → String
  | .projection => "projection"
  | .distinct => "distinct"
  | .groupedSum => "grouped-sum"

structure Site where
  name : Name
  table : Name
  argument : E
  kind : Kind
  keepInput : Bool
  alias : Option Name
  predicate : Option E
  ordering : List Advanced.OrderBy

private def predicateOK : Option E → Bool
  | none => true
  | some (.binary .eq (.column none _ none) (.literal (.text _))) => true
  | some (.binary .lt (.column none _ none) (.literal (.int n))) => n ≤ 2147483647
  | _ => false

private def orderOK (arg : E) (keep : Bool) : List Advanced.OrderBy → Bool
  | [] => true
  | [⟨.literal (.int 1),.basic _,_⟩] => true
  | [⟨.column none n none,.basic _,_⟩] => keep && arg == .column none n none
  | _ => false

/-- Retain the same grouping expression on both sides of SUM. The
substitution below witnesses only type checking, never an optimizer
rewrite or an assertion about how often a volatile function runs. -/
def site? (q : Q) : Option Site := do
  let ⟨.select ⟨items,some (.table table none [] none),pred,groups,none,distinct,[]⟩,
    [],false,order,none,none,[],false⟩ := q | none
  guard (predicateOK pred && RoutineContract.exactIdentifier table &&
    !InitialCatalog.catalogNames.contains table)
  match items, groups with
  | [.expression (.aggregate .sum (.call [fn] [arg]) false) label], [key] =>
    guard (!distinct && key == .call [fn] [arg] && order.isEmpty &&
      (arg matches .column none _ none))
    return ⟨fn,table,arg,.groupedSum,false,label,pred,order⟩
  | [.expression (.call [fn] [arg]) label], [] =>
    guard (orderOK arg false order)
    return ⟨fn,table,arg,if distinct then .distinct else .projection,false,label,pred,order⟩
  | [.expression left none,.expression (.call [fn] [arg]) label], [] =>
    guard (!distinct && left == arg && (arg matches .column none _ none) && orderOK arg true order)
    -- Replacing an identity function with its argument must not turn two
    -- different outputs into identical Vars during ORDER BY name lookup.
    if let [⟨.column none key none,_,_⟩] := order then guard (key != label.getD fn)
    return ⟨fn,table,arg,.projection,true,label,pred,order⟩
  | _,_ => none

def Site.input (s : Site) (tables : Catalog) : Bool := Id.run do
  let [t] := tables.filter (·.matchesReference s.table none) | return false
  match s.argument with
  | .column none key none =>
    let [c] := t.columns.filter (·.name == key) | return false
    return RoutineContract.routineType c.type == some .int32
  | .literal (.int n) => return n ≤ 2147483647
  | _ => return false

def Site.child (s : Site) (offset : Option Nat) : Q :=
  let value := applyOffset s.argument offset
  let grouped := decide (s.kind = .groupedSum)
  let target := if grouped then Advanced.Expr.aggregate .sum value false else value
  let label := s.alias.getD (if grouped then "sum" else s.name)
  let first := if s.keepInput then [Advanced.SelectItem.expression s.argument none] else []
  let core : Advanced.Select := {
    items := first ++ [.expression target (some label)]
    source := some (.table s.table none [] none)
    whereClause := s.predicate
    groupBy := if grouped then [value] else []
    distinct := decide (s.kind = .distinct) }
  {body := .select core, orderBy := s.ordering}

structure Certificate (schema : String) (q : Q) where
  site : Site
  shape : site? q = some site
  snapshot : SuppliedAbsentCall.Snapshot
  tablesOnly : String
  supplied : SuppliedIdentityPlan.inventory? schema = some (snapshot,tablesOnly)
  input : site.input snapshot.tables = true
  routine : Routine
  unique : snapshot.registry.definitions = [routine]
  visible : site.name = routine.name ∧ site.name ∉ InitialCatalog.routineNames ∧
    site.name ∉ InitialCatalog.catalogNames ∧ site.name ∉ snapshot.tables.map CatalogTable.name
  definition : Definition routine
  body : RoutineContract.Certificate .basicV37 snapshot.tables routine {}
  descriptor : Descriptor.Certificate .basicV37 snapshot.tables [] (site.child definition.addend)

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  match shape : site? q with
  | none => none
  | some s =>
    guard (RoutineContract.exactIdentifier s.name && s.alias.all RoutineContract.exactIdentifier)
    match supplied : SuppliedIdentityPlan.inventory? schema with
    | none => none
    | some (snap,source) =>
      match single : snap.registry.definitions with
      | [r] =>
        if input : s.input snap.tables then
          if visible : s.name = r.name ∧ s.name ∉ InitialCatalog.routineNames ∧
              s.name ∉ InitialCatalog.catalogNames ∧ s.name ∉ snap.tables.map CatalogTable.name then
            let d ← definition? r
            let body ← (RoutineContract.check .basicV37 snap.tables r).toOption
            let desc ← (Descriptor.check .basicV37 snap.tables [] (s.child d.addend) 1024).toOption
            return ⟨s,shape,snap,source,supplied,input,r,single,visible,d,body.down,desc⟩
        none
      | _ => none

variable {schema : String} {q : Q}

theorem Certificate.selected (c : Certificate schema q) {f : Routine}
    (member : f ∈ c.snapshot.registry.definitions) :
    f.name = c.site.name ∧ f.properties = [.parallelSafety c.definition.safety] := by
  rw [c.unique] at member
  rw [List.mem_singleton.mp member, c.visible.1]
  exact ⟨rfl,c.definition.properties⟩

def Certificate.fields (c : Certificate schema q) : List (String × Json) :=
  [("parallelCall",Json.mkObj [
    ("schema",toJson "public"),("callee",toJson c.site.name),
    ("safety",toJson c.definition.safety),("kind",toJson c.site.kind.label),
    ("inputOid",toJson (23 : Nat)),("resultOid",toJson (23 : Nat)),
    ("addend",toJson c.definition.addend)])]

structure Plan (schema : String) (opts : List ExplainOption) (q : Q) where
  options : ExplainContract.OptionsValid opts
  noExecution : explainFlag opts .analyze = false
  child : Certificate schema q

def plan? (schema : String) (opts : List ExplainOption) (q : Q) :
    Option (Plan schema opts q) := do
  if h : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    return ⟨h.1,h.2,← check? schema q⟩
  none

end SQLean.SuppliedParallelCall
