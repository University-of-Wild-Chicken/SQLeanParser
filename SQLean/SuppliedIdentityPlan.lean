import SQLean.SuppliedExplain
import SQLean.SuppliedView
import SQLean.RoutineContract.Checker

/-! EXPLAIN over an installed PL/pgSQL int4 identity in FROM. The derived
SELECT below witnesses the result descriptor of the range item. An
immutable routine can run while planning even without EXPLAIN ANALYZE.
Require the actual scalar RETURN and a bounded literal argument. -/
namespace SQLean.SuppliedIdentityPlan
open Advanced SelectContract
open Lean (Json toJson)

def profileName := "sqlean-pg16-installed-int4-range-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The visible public routine and field descriptors match their stored definitions. Stock PL/pgSQL and built-ins, ordinary public tables, no shadowing, hooks, row policies, temporary objects or concurrent changes.",
  "The caller has SELECT and EXECUTE privileges. Only non-executing EXPLAIN descriptors are covered. No plan shape, statistics, result order or random value is predicted."]

/-- A volatility attribute alone does not establish an identity. The
only local read must refer to the sole IN parameter, never FOUND. -/
structure Definition (r : Routine) where
  parameter : Name
  input : r.arguments = [⟨some parameter,⟨.int,[]⟩,.input⟩]
  result : r.result = .scalar ⟨.int,[]⟩
  immutable : r.properties = [.volatility "immutable"]
  ordinary : parameter ≠ "found" ∧ parameter.startsWith "$" = false
  program : r.body = .plpgsql (.returnValue (.column none parameter none) .done)

def definition? (r : Routine) : Option (Definition r) := do
  guard (!r.replace && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty &&
    r.schema == some "public")
  match input : r.arguments, result : r.result, props : r.properties, body : r.body with
  | [⟨some n,⟨.int,[]⟩,.input⟩], .scalar ⟨.int,[]⟩, [.volatility "immutable"],
      .plpgsql (.returnValue (.column none v none) .done) =>
    if ok : n = v ∧ n ≠ "found" ∧ n.startsWith "$" = false then
      return ⟨n,input,result,props,ok.2,by rw [body,ok.1]⟩
    none
  | _,_,_,_ => none

/-- A scalar function scan with a bare alias supplies one int4 column
with that name. No caller of this rule can use the function row as a
composite. The literal has no lateral dependency. -/
structure Scan where
  name : Name
  alias : Name
  argument : Nat
  lateral : Bool
  small : argument ≤ 2147483647

def Scan.source (s : Scan) : Advanced.From :=
  .rangeFunction (.call [s.name] [.literal (.int s.argument)]) (some s.alias) [] s.lateral false

def Scan.derived (s : Scan) : Advanced.From :=
  .derived {body := .select {items := [.expression (.literal (.int s.argument)) (some s.alias)]}}
    s.alias [] s.lateral

private def scan? : Advanced.From → Option Scan
  | .rangeFunction (.call [name] [.literal (.int n)]) (some label) [] lat false =>
    if h : n ≤ 2147483647 then some ⟨name,label,n,lat,h⟩ else none
  | _ => none

private def right? (item : Advanced.From) : Option (Scan × Advanced.From) := do
  if let some s := scan? item then return (s,s.derived)
  let .derived ⟨.select ⟨items,some src,none,[],none,false,[]⟩,[],false,[],none,none,[],false⟩
      name [] false := item | none
  let s ← scan? src
  guard (name == s.alias && !s.lateral &&
    (items == [.all none none] || (s.alias != "random" &&
      items == [.all none none,.expression (.call ["random"] []) none])))
  return (s,.derived {body := .select {items := items, source := some s.derived}} name [] false)

private def filter (key label : Name) : Advanced.Expr → Bool
  | .binary .eq (.column none l none) (.column none r none) =>
      (l == label && r == key) || (r == label && l == key)
  | .binary .eq (.column none l none) (.literal (.int n)) => l == label && n ≤ 2147483647
  | .inQuery (.column none l none)
      ⟨.select ⟨[.expression (.literal (.int n)) none],none,none,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ => l == label && n ≤ 2147483647
  | _ => false

/-- Restrict both the original use of the function and every reference
to its output. Preserve join type, comma namespace, optional random()
target, aliases and outer-join null extension in the checked child. -/
def project? (tables : Catalog) (q : Advanced.Query) : Option (Scan × Advanced.Query) := do
  let ⟨.select ⟨items,some (.join kind left right cond),pred,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | none
  let .table table none [] none := left | none
  let [t] := tables.filter (·.matchesReference table none) | none
  let .expression (.column none key none) none :: rest := items | none
  let [col] := t.columns.filter (·.name == key) | none
  guard (RoutineContract.routineType col.type == some .int32)
  let (s,derived) ← right? right
  guard (RoutineContract.exactIdentifier s.alias && s.alias != table && key != "random" &&
    !t.columns.any (·.name == s.alias) && !SuppliedAbsentCall.systemFields.contains s.alias &&
    (rest.isEmpty || rest == [.expression (.column none s.alias none) none] ||
      rest == [.all (some s.alias) none]))
  match kind,cond,pred with
  | .cross,.comma,some e => guard (filter key s.alias e)
  | _,.on (.binary .eq (.column none a none) (.column none b none)),none =>
    guard (kind != .cross && a == key && b == s.alias && !s.lateral)
  | _,_,_ => none
  let replacement := Advanced.From.join kind left derived cond
  return (s,{body := .select {items := items, source := some replacement, whereClause := pred}})

inductive Descriptor (tables : Catalog) (source : String) (q : Advanced.Query) where
  | plain (cert : SelectContract.Descriptor.Certificate .basicV37 tables [] q)
  | nested (cert : SuppliedNestedScopes.Certificate source q) (good : cert.issue = none)

private def descriptor? (tables : Catalog) (source : String) (q : Advanced.Query) :
    Option (Descriptor tables source q) := do
  if let .ok cert := SelectContract.Descriptor.check .basicV37 tables [] q 1024 then
    return .plain cert
  let cert ← SuppliedNestedScopes.check? source q
  if ok : cert.issue = none then return .nested cert ok
  none

def inventory? (schema : String) : Option (SuppliedAbsentCall.Snapshot × String) := do
  let snap ← SuppliedAbsentCall.decode? schema
  guard (snap.registry.dropConditions.isNone && SuppliedView.ordinary snap.tables)
  let raw ← (Json.parse schema >>= (·.getObjVal? "tables")).toOption
  let source := (Json.mkObj [("tables",raw)]).compress
  guard (SuppliedAbsentCall.definitionInput source &&
    (Advanced.decodeCatalogJson source).toOption == some snap.tables)
  return (snap,source)

structure Certificate (schema : String) (opts : List ExplainOption) (q : Advanced.Query) where
  options : ExplainContract.OptionsValid opts
  noExecution : explainFlag opts .analyze = false
  snapshot : SuppliedAbsentCall.Snapshot
  tablesOnly : String
  supplied : inventory? schema = some (snapshot,tablesOnly)
  routine : Routine
  unique : snapshot.registry.definitions = [routine]
  identity : Definition routine
  body : RoutineContract.Certificate .basicV37 snapshot.tables routine {}
  scan : Scan
  child : Advanced.Query
  site : project? snapshot.tables q = some (scan,child)
  visible : scan.name = routine.name ∧ scan.name ∉ InitialCatalog.routineNames ∧
    scan.name ∉ InitialCatalog.catalogNames ∧ scan.name ∉ snapshot.tables.map CatalogTable.name
  checked : Descriptor snapshot.tables tablesOnly child

def check? (schema : String) (opts : List ExplainOption) (q : Advanced.Query) :
    Option (Certificate schema opts q) := do
  if opt : ExplainContract.OptionsValid opts ∧ explainFlag opts .analyze = false then
    match supplied : inventory? schema with
    | some (snap,source) =>
      match single : snap.registry.definitions, site : project? snap.tables q with
      | [r], some (scan,child) =>
        if visible : scan.name = r.name ∧ scan.name ∉ InitialCatalog.routineNames ∧
            scan.name ∉ InitialCatalog.catalogNames ∧ scan.name ∉ snap.tables.map CatalogTable.name then
          let identity ← definition? r
          let body ← (RoutineContract.check .basicV37 snap.tables r).toOption
          let checked ← descriptor? snap.tables source child
          return ⟨opt.1,opt.2,snap,source,supplied,r,single,identity,body.down,scan,child,site,visible,checked⟩
        none
      | _,_ => none
    | none => none
  else none

variable {schema : String} {opts : List ExplainOption} {q : Advanced.Query}

theorem Certificate.selected (c : Certificate schema opts q) {f : Routine}
    (member : f ∈ c.snapshot.registry.definitions) : f.name = c.scan.name := by
  rw [c.unique] at member
  rw [List.mem_singleton.mp member,c.visible.1]

def Certificate.fields (c : Certificate schema opts q) : List (String × Json) :=
  [("explainedProfile",toJson profileName),("identityRange",Json.mkObj [
    ("callee",toJson c.scan.name),("schema",toJson c.routine.schema),("language",toJson "plpgsql"),
    ("parameter",toJson c.identity.parameter),("argument",toJson c.scan.argument),
    ("typeOid",toJson (23 : Nat)),("alias",toJson c.scan.alias),("lateral",toJson c.scan.lateral)])]

end SQLean.SuppliedIdentityPlan
