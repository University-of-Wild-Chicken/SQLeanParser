import SQLean.SuppliedGenericExplain
import SQLean.SuppliedScopes
import SQLean.PLpgSQL.Initial

/-! Caller analysis for PL/pgSQL plan filters. Keep the descriptor of
the outer SELECT separate from validation of the SQL string used when
the installed function opens its cursor. -/
namespace SQLean.SuppliedExplainFilter
open Advanced SelectContract
open Lean (Json toJson)
abbrev Q := Advanced.Query
abbrev E := Advanced.Expr

def profileName := "sqlean-pg16-installed-explain-filter-v0.1"

def conditions := SuppliedAbsentCall.conditions ++ [
  "The supplied public functions are installed with these PL/pgSQL definitions. The tables and column types are as supplied, without temporary shadowing or concurrent changes. The caller has SELECT and EXECUTE privileges.",
  "The descriptor belongs to the outer SELECT. The embedded statement uses stock PostgreSQL 16.15 operators and settings. Except for an explicit option conflict, runtime errors, regular expression evaluation, plan contents, JSON values and row counts are external."]

inductive Kind where
  | text | jsonb | memoize
  deriving BEq, DecidableEq

def Kind.label : Kind → String
  | .text => "text"
  | .memoize => "memoize"
  | .jsonb => "jsonb"

def lead := "explain (analyze, costs off, summary off, timing off) "

private def locals (names : List Name) : Bool :=
  names.Nodup && names.all fun n =>
    RoutineContract.exactIdentifier n && n != "found" && !n.startsWith "$"

/-- Reconstruct the exact text passed to SPI. A different format string,
an executable USING argument or a shadowed formal requires another rule. -/
def definition? (r : Routine) : Option Kind := do
  guard (!r.replace && r.schema == some "public" && RoutineContract.exactIdentifier r.name &&
    r.properties.isEmpty && r.defaults.isEmpty && r.writtenTypes.isEmpty && r.typeColumns.isEmpty)
  let .plpgsql (.declared ds (.forExecute none [line] (.runtime cmd) [] body tail) .done) := r.body | none
  let row := PLDeclaration.scalar {name := line,type := ⟨.text,[]⟩}
  match r.arguments with
  | [⟨some arg,⟨.text,[]⟩,.input⟩,⟨some flag,⟨.named none "bool",[]⟩,.input⟩] =>
    guard (locals [line,arg,flag] && ds == [row] && tail == .done &&
      cmd == .call ["format"] [.literal (.text (lead ++ "%s")),.column none arg none] &&
      r.result == .setOf ⟨.text,[]⟩ && PLpgSQL.Initial.filterLoop line (some flag) 32 body)
    return .memoize
  | [⟨none,⟨.text,[]⟩,.input⟩] =>
    guard (cmd == .parameter (.numbered 1))
    if r.result == .setOf ⟨.text,[]⟩ then
      guard (locals [line] && ds == [row] && tail == .done &&
        PLpgSQL.Initial.filterLoop line none 32 body)
      return .text
    let .returnValue (.cast (.column none acc none) ⟨.jsonb,[]⟩) .done := tail | none
    let dest : PLDeclaration := .scalar {name := acc,type := ⟨.text,[]⟩, initializer := some (.literal (.text ""))}
    let value := Advanced.Expr.column none line none
    guard (locals [acc,line] && ds == [dest,row] && r.result == .scalar ⟨.jsonb,[]⟩ &&
      body == .assign line (.call ["regexp_replace"] [value,.literal (.text "\\m\\d+\\M"),
        .literal (.text "0"),.literal (.text "g")])
        (.assign acc (.concat (.column none acc none) value) .done))
    return .jsonb
  | _ => none

structure Site where
  name : Name
  kind : Kind
  argument : String
  output : OutputColumn

def Site.command (s : Site) : String :=
  (if s.kind == .memoize then lead else "") ++ s.argument

private def textColumn (name : Name) : OutputColumn := ⟨name,⟨.text,true⟩,some .databaseDefault⟩

/-- A one-dimensional text array literal with ordinary unquoted elements. -/
private def path (v : String) : Bool :=
  v.startsWith "{" && v.endsWith "}" &&
  (((v.drop 1).dropEnd 1).toString.splitOn ",").all fun key =>
    !key.trimAscii.isEmpty && key.trimAscii.toString.toLower != "null" &&
    key.toList.all fun c => c.isAlphanum || c == ' ' || c == '_'

private def jsonSource : Nat → E → Option (Name × String)
  | _+1,.call [fn] [.literal (.text sql)] => some (fn,sql)
  | fuel+1,.pgScalar (.operatorCall ⟨[],"#-",false⟩ false) [e,.literal (.text key)] => do
    guard (path key)
    jsonSource fuel e
  | _,_ => none

def site? (q : Q) : Option Site := do
  let ⟨.select ⟨[.expression target alias],src,pred,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | none
  guard (alias.all RoutineContract.exactIdentifier)
  match target,src,pred with
  | .call [fn] [.literal (.text sql)],none,none =>
    return ⟨fn,.text,sql,textColumn (alias.getD fn)⟩
  | .call [fn] [.literal (.text sql),.literal (.bool _)],none,none =>
    return ⟨fn,.memoize,sql,textColumn (alias.getD fn)⟩
  | .literal (.bool _),some (.rangeFunction (.call [fn] [.literal (.text sql)]) (some n) [] false false),
      some (.regex (.column none ref none) (.literal (.text _)) false false) =>
    guard (ref == n && RoutineContract.exactIdentifier n)
    return ⟨fn,.text,sql,⟨alias.getD "?column?",⟨.bool,false⟩,none⟩⟩
  | .jsonAccess .path e (.literal (.text key)),none,none =>
    guard (path key)
    let (fn,sql) ← jsonSource 32 e
    return ⟨fn,.jsonb,sql,⟨alias.getD "?column?",⟨.jsonb,true⟩,none⟩⟩
  | .call ["jsonb_pretty"] [e],none,none =>
    let (fn,sql) ← jsonSource 32 e
    return ⟨fn,.jsonb,sql,textColumn (alias.getD "jsonb_pretty")⟩
  | _,_,_ => none

/-- No nested application can invoke an installed routine in these
children. The ordinary and lateral checkers resolve the actual columns. -/
private def equalFields : E → Bool
  | .binary .eq (.column (some _) _ none) (.column (some _) _ none) => true
  | _ => false

private def joined : Advanced.From → Bool
  | .join .inner (.table _ (some _) [] none) (.table _ (some _) [] none) (.on test) =>
    equalFields test
  | .join .cross (.table _ (some _) [] none)
      (.derived ⟨.select ⟨[.expression (.column (some _) _ none) none],
        some (.table _ (some _) [] none),some test,[],none,false,[]⟩,
        [],false,[],none,some (.literal (.int 0)),[],false⟩ _ [] true) .comma => equalFields test
  | _ => false

def closedChild : Q → Bool
  | ⟨.select ⟨[.all none none],some (.table _ _ [] none),none,[],none,false,[]⟩,
      [],false,order,none,none,[],false⟩ =>
    order.all fun o => (o.expr matches .column none _ none) && (o.direction matches .basic _)
  | ⟨.select ⟨[.expression .countAll none,
      .expression (.aggregate .avg (.column (some _) _ none) false) none],some src,
      some (.binary .lt (.column (some _) _ none) (.literal (.int n))),[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ => n ≤ 2147483647 && joined src
  | _ => false

inductive Command (tables : Catalog) (opts : List ExplainOption) (q : Q) where
  | simple (closed : closedChild q = true)
      (plan : ExplainContract.Certificate .basicV37 tables [] (.explain opts q))
  | lateral (closed : closedChild q = true) (cols : List ExplainContract.PlanColumn)
      (plan : SuppliedScopes.Statement tables (.explain opts q) (.explained cols))
  | generic (inferred : SuppliedGenericExplain.Generic tables opts q)
  | conflict (enabled : explainFlag opts .genericPlan = true ∧ explainFlag opts .analyze = true)
      (options : explainOptionError opts = none)
      (inferred : SuppliedGenericExplain.inferred tables q = true)
      (child : Descriptor.Certificate .basicV37 tables SuppliedGenericExplain.params q)

def Command.sqlstate {tables opts q} : Command tables opts q → Option String
  | .conflict .. => some "22023"
  | _ => none

theorem conflict_invalid {opts : List ExplainOption}
    (enabled : explainFlag opts .genericPlan = true ∧ explainFlag opts .analyze = true) :
    ¬ ExplainContract.OptionsValid opts := by
  intro ok
  have h := ok.2.2.2 enabled.1
  simp [enabled.2] at h

def command? (tables : Catalog) (opts : List ExplainOption) (q : Q) :
    Option (Command tables opts q) := do
  if h : closedChild q = true then
    if let .ok plan := ExplainContract.check .basicV37 tables [] opts q then
      return .simple h plan
    let some ⟨.explained cols,proof⟩ := SuppliedScopes.analyze? tables (.explain opts q) | none
    return .lateral h cols proof
  if let some g := SuppliedGenericExplain.analyze? tables opts q then return .generic g
  if h : (explainFlag opts .genericPlan = true ∧ explainFlag opts .analyze = true) ∧
      explainOptionError opts = none ∧ SuppliedGenericExplain.inferred tables q = true then
    let child ← (Descriptor.check .basicV37 tables SuppliedGenericExplain.params q 1024).toOption
    return .conflict h.1 h.2.1 h.2.2 child
  none

def parse? (sql : String) : Option (List ExplainOption × Q) := do
  let raw ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first raw.lexical.pieces raw.grammatical.tree).isNone
  let .explain opts q ← (Advanced.parse sql).toOption | none
  return (opts,q)

def inventory (snap : SuppliedAbsentCall.Snapshot) : Bool :=
  (snap.registry.definitions.map Routine.name).Nodup &&
  -- A unary unknown literal can select an implicit table array cast
  -- (e.g. _items) before best-match resolution of a text overload.
  snap.registry.definitions.all fun r => !r.name.startsWith "_" && (definition? r).isSome &&
    !InitialCatalog.routineNames.contains r.name && !InitialCatalog.catalogNames.contains r.name &&
    !(snap.tables.map CatalogTable.name).contains r.name

structure Certificate (schema : String) (q : Q) where
  site : Site
  caller : site? q = some site
  snapshot : SuppliedAbsentCall.Snapshot
  reduced : String
  supplied : SuppliedIdentityPlan.inventory? schema = some (snapshot,reduced)
  valid : inventory snapshot = true
  routine : Routine
  unique : snapshot.registry.definitions.filter (·.name == site.name) = [routine]
  program : definition? routine = some site.kind
  options : List ExplainOption
  child : Q
  parsed : parse? site.command = some (options,child)
  jsonFormat : site.kind = .jsonb → explainFormat options = .json
  checked : Command snapshot.tables options child

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  match caller : site? q with
  | none => none
  | some s =>
    match source : SuppliedIdentityPlan.inventory? schema with
    | none => none
    | some (snap,reduced) =>
      if ok : inventory snap = true then
        match unique : snap.registry.definitions.filter (·.name == s.name), parsed : parse? s.command with
        | [r],some (opts,child) =>
          if h : definition? r = some s.kind ∧ (s.kind = .jsonb → explainFormat opts = .json) then
            return ⟨s,caller,snap,reduced,source,ok,r,unique,h.1,opts,child,parsed,h.2,
              ← command? snap.tables opts child⟩
          none
        | _,_ => none
      else none

def Certificate.fields {schema q} (c : Certificate schema q) : List (String × Json) :=
  [("explainFilter",Json.mkObj ([
    ("schema",toJson "public"),("callee",toJson c.site.name),
    ("kind",toJson c.site.kind.label),("embedded",toJson c.site.command)] ++
    c.checked.sqlstate.toList.map fun code => ("executionSqlstate",toJson code)))]

end SQLean.SuppliedExplainFilter
