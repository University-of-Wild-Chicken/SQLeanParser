import SQLean.PLpgSQL.RowCalls
import SQLean.AdvancedPretty

/-! A concrete independent call under a standalone composite result.
The compact environment still has zero application tables. In particular
a standalone composite has a pg_class identity, but scanning it as a
relation fails before any columns can be projected. -/
namespace SQLean.PLpgSQL.RowInvocation
open Advanced SelectContract RowEntry
open Lean (Json toJson)

structure Scenario where
  fields : List (Name × ScalarType)
  args : List Int := []
  source : Option Json := none

def Scenario.types (s : Scenario) (target : Name) : Catalog :=
  [{name := target, schema := some "public", columns := s.fields.map fun (n,t) =>
     {name := n, type := t.dataType}}]

def Scenario.doc (s : Scenario) : Json :=
  Json.mkObj ([("tables",Json.arr #[]),("routineInvocationArguments",toJson s.args)] ++
    (s.source.map fun src => [("plpgsqlRowSource",src)]).getD [])

/-- The only programs in this fragment that open a relation. In the
two-scan case the first, static query opens it before EXECUTE. -/
def readTarget : Use r → Option Name
  | .scan proof => some proof.plan.relation
  | .conflict proof => some proof.plan.relation
  | .stream proof => match proof.plan with
    | .firstRow t _ => some t
    | _ => none
  | _ => none

private def fresh (n : Name) : Bool :=
  RuntimeSQL.simpleIdentifier n && !InitialCatalog.catalogNames.contains n &&
    !InitialCatalog.relationNames.contains n && !InitialCatalog.routineNames.contains n

/-- Choose one reproducible context from the typed operation. Close helper
and sequence absence only when adding the result and routine to the stock
namespace cannot supply either binding. -/
def scenario? {r : Routine} (p : RowEntry.Plan r) : Option Scenario := do
  let t := p.header.target
  guard (fresh t && !t.startsWith "_" && t.utf8ByteSize < 63 &&
    fresh r.name && r.name != t && r.schema.all (· == "public") &&
    r.properties.isEmpty && r.defaults.isEmpty && r.typeColumns.isEmpty && r.writtenTypes.isEmpty)
  match p.use with
  | .pair .. | .mismatch .. => return {fields := [("x",.int32),("y",.varchar [])]}
  | .scan _ => return {fields := [("x",.int32)]}
  | .conflict proof =>
    let a := proof.plan.first
    let b := proof.plan.second
    guard (ScanTransfer.ordinary t a && ScanTransfer.ordinary t b && a != b)
    return {fields := [(a,.int64),(b,.int64)]}
  | .stream proof =>
    match proof.plan with
    | .firstRow _ col =>
      guard (ScanTransfer.ordinary t col)
      return {fields := [(col,.int32)], args := [0]}
    | .sequence _ seq =>
      guard (fresh seq && seq != t && seq != r.name)
      return {
        fields := [("x",.int32),("y",.int64)]
        args := [1,1]
        source := some (Json.mkObj [("sequence",seq),("lookup","absent")])}
    | .mapped _ fn .. =>
      guard (fresh fn && fn != t && fn != "_" ++ t && fn != r.name)
      return {
        fields := [("t",.text),("i",.int32),("b",.bool)]
        args := [0]
        source := some (Json.mkObj [("function",fn),("candidates",Json.arr #[]),("calls",Json.arr #[])])}
    | .slices _ => none

/-- In a catalog of standalone types only, opening the very object
which supplied the descriptor hits RELKIND_COMPOSITE_TYPE. No scan
observations or column-resolution assumptions enter this rule. -/
inductive Invokes (p : RowEntry.Plan r) (types : Catalog) (doc : Json) : RowCalls.Outcome → Prop
  | wrongKind (reads : readTarget p.use = some p.header.target)
      (bound : tableRow? types none p.header.target = some columns) :
      Invokes p types doc (.error "42809")
  | evaluate (noScan : readTarget p.use = none) (call : RowCalls.Call p [] types doc) :
      Invokes p types doc call.outcome

theorem unique {p : RowEntry.Plan r} {types doc a b}
    (first : Invokes p types doc a) (second : Invokes p types doc b) : a = b := by
  cases first with
  | wrongKind reads _ =>
    cases second with
    | wrongKind => rfl
    | evaluate noScan _ => rw [reads] at noScan; contradiction
  | evaluate noScan call =>
    cases second with
    | wrongKind reads _ => rw [reads] at noScan; contradiction
    | evaluate _ other => exact call.unique other

structure Certificate (r : Routine) where
  plan : RowEntry.Plan r
  scenario : Scenario
  selected : scenario? plan = some scenario
  columns : List OutputColumn
  bound : tableRow? (scenario.types plan.header.target) none plan.header.target = some columns
  context : ∃ ctx, RoutineContract.plContext? r [] {compositeTypes := scenario.types plan.header.target} =
      some ctx ∧ ctx.rowResult = some (.named columns) ∧ ctx.rowSet = plan.header.many
  outcome : RowCalls.Outcome
  proof : Invokes plan (scenario.types plan.header.target) scenario.doc outcome

def check? (r : Routine) (pending : Json) : Option (Certificate r) := do
  let p ← RowEntry.plan? r
  guard (pending == RowCalls.pending p)
  match selected : scenario? p with
  | none => none
  | some s =>
    let types := s.types p.header.target
    match h : tableRow? types none p.header.target with
    | none => none
    | some cols =>
      have ctx := p.header.instantiate [] {compositeTypes := types} cols h
      match read : readTarget p.use with
      | some rel =>
        if same : rel = p.header.target then
          return ⟨p,s,selected,cols,h,ctx,.error "42809",
            .wrongKind (read.trans (congrArg some same)) h⟩
        else none
      | none =>
        let call ← RowCalls.check? p [] types s.doc
        return ⟨p,s,selected,cols,h,ctx,call.outcome,.evaluate read call⟩

def Certificate.issue (c : Certificate r) : Option String :=
  match c.outcome with
  | .ok _ => none
  | .error state => some state

def Certificate.conditions (c : Certificate r) : List String := [
  "Independent FROM invocation after installing the declaration with the displayed standalone public composite. This invocation supplies its own type layout separately from the CREATE check.",
  "Stock PostgreSQL 16.15 with PL/pgSQL, UTF8, default settings, search path and casts. The only public objects are this routine, its standalone result and the associated array. No temporary objects, hooks or intervening errors.",
  "Call public." ++ r.name ++ " with the displayed int4 arguments " ++
    (toJson c.scenario.args).compress ++ ". The result type public." ++ c.plan.header.target ++
    " has exactly these nullable live fields in order (" ++
    String.intercalate ", " (c.scenario.fields.map fun (n,t) => n ++ " " ++ t.dataType.toSql) ++ ")."]

def Certificate.report (c : Certificate r) : Json :=
  let result := match c.outcome with
    | .ok rows => [("sqlstate",toJson "00000"),("rows",toJson rows)]
    | .error state => [("sqlstate",toJson state)]
  let columns := c.scenario.fields.map fun (n,t) =>
    Json.mkObj [("name",n),("type",t.dataType.toSql.toLower)]
  let desc := Json.mkObj [("schema","public"),("name",c.plan.header.target),
    ("exposeUnqualified",toJson true),("columns",toJson columns)]
  Json.mkObj ([("operation",toJson (RowCalls.operation c.plan.use)),("routine",toJson r.name),
    ("returnsSet",toJson c.plan.header.many),("relationRead",toJson (readTarget c.plan.use)),
    ("environment",c.scenario.doc.setObjVal! "plpgsqlCompositeTypes" (Json.arr #[desc]))] ++ result)

end SQLean.PLpgSQL.RowInvocation
