import SQLean.InitialCatalog.Query
import SQLean.PreparedContract.Report
import SQLean.InitialCatalog.SystemRelations
import SQLean.CursorContract.Report
import SQLean.TransactionControl.Json
import SQLean.TwoPhaseContract

/-! Initial-session projections for a single top-level client command.
The caller must exclude explicit snapshots. PostgreSQL checks cursor
options and the SELECT before requiring an active transaction, whereas
LOCK TABLE requires an active transaction before resolving its targets. -/
namespace SQLean.InitialCatalog.Session
open Advanced SelectContract
open Lean (Json toJson)

def portals : CursorContract.State := ⟨.idle, false, []⟩

def control : TransactionControlContract.State :=
  { transaction := .idle, database := "postgres", schemas, searchPath := ["pg_catalog", "public"]
    relations := [], constraints := [] }

def prepared : TwoPhaseContract.Site :=
  { database := "postgres", role := "sqlean_test", superuser := true
    maxPrepared := 0, entries := [], accessedTemporary := false
    exportedSnapshot := false, pendingNotify := false }

theorem no_fetch (h : CursorContract.Transition p tables params portals (.fetch move dir n) after out) :
    False := by
  cases h with
  | fetch binding _ _ => simp [CursorContract.named, portals] at binding

theorem no_close (h : CursorContract.Transition p tables params portals (.close (some n)) after out) :
    False := by
  cases h with
  | close binding => simp [CursorContract.named, portals] at binding

theorem must_hold (h : CursorContract.Transition p tables params portals (.declare d) after out) :
    CursorContract.held d = true := by
  cases h with
  | declare _ _ tx _ => exact tx.resolve_left (by decide)

theorem no_lock (h : TransactionControlContract.Transition control (.lockTable t ts mode nowait) after out) :
    False := by
  cases h with
  | lock live _ => cases live

theorem no_named_constraint
    (h : TransactionControlContract.Transition control (.setConstraints (some (r,rest)) defer) after out) :
    False := by
  cases h with
  | set _ _ chosen _ =>
    cases chosen with
    | named bindings =>
      cases bindings with
      | cons _ _ _ bound found _ _ =>
        apply found
        rw [← bound]
        cases hs : r.schema <;> simp [TransactionControlContract.resolveConstraints, hs, control]

theorem no_finish :
    ¬ TwoPhaseContract.Transition .idle (some prepared) (.finish commit gid) out tag :=
  TwoPhaseContract.rejectedFinish (code := "42704") rfl

structure Result where
  profile : String
  failure : Option Diagnostic
  fields : List (String × Json) := []
  conditions : List String :=
    ["One top-level command on an idle, read-write connection to postgres, without open portals, pending constraint events or concurrent catalog changes."]

private def rejected (profile code message : String) : Result :=
  {profile, failure := some ⟨"postgresql." ++ code, message⟩}

private def firstTable : Advanced.From → Option (Option Name × Name)
  | .join _ left _ _ => firstTable left
  | .decorated _ (.database _) _ => none
  | .decorated inner .. => firstTable inner
  | .table n _ _ ns => some (ns,n)
  | _ => none

/-- Only walk the first FROM item under a locking clause. Expression lookup
in the presence of locking has its own rules. A missing schema in a SELECT
range variable yields undefined_table. -/
private def absentRange (q : Advanced.Query) : Option QueryLookup.Error := do
  guard q.ctes.isEmpty
  let query := match q.body with | .fetchWithTies inner => inner | _ => q
  guard query.ctes.isEmpty
  let .select s := query.body | none
  let (ns,n) ← s.source.bind firstTable
  guard (TableNamespace.idOK n && ns.all TableNamespace.idOK)
  guard (ns == some "public" || ns.any unknownSchema ||
    (ns.all (· == "pg_catalog") && !relationNames.contains n))
  return .noRelation (String.intercalate "." (ns.toList ++ [n]))

/-- A bare integer generate_series in the target list is a legal SRF site.
Resolve the very same call in a range table using the existing overload
derivation. This suffices only for the non-holdable transaction check,
without inferring a portal descriptor from a different target list. -/
private def checkedSeries (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.expression call@(.call path args) _],none,none,[],none,false,[]⟩,
      [],false,[],none,none,[],false⟩ := q | return false
  unless (path == ["generate_series"] || path == ["pg_catalog","generate_series"]) &&
      (args.length == 2 || args.length == 3) && args.all (fun
        | .literal (.int n) => n ≤ 2147483647
        | _ => false) do return false
  return (checkSource 1024 .basicV37 [] [] [] (some (.rangeFunction call none [] false false))).isOk

/-- First error in a closed single SELECT, before opening a cursor.
An EXISTS child resolves its first range before target expressions. -/
private def cursorInput (q : Advanced.Query) : Option (String × String) := do
  let ⟨.select sel,[],false,[],none,none,[],false⟩ := q | none
  match sel with
  | ⟨[.expression e _],none,none,[],none,false,[]⟩ =>
    guard (e matches .parameter (.numbered _) | .cast (.parameter (.numbered _)) ⟨.int,[]⟩)
    return ("42P02","A top-level cursor has no bound parameter")
  | ⟨[],none,none,[.setToDefault],none,false,[]⟩ =>
    return ("42601","DEFAULT is not allowed in GROUP BY")
  | ⟨[.expression (.literal (.int i)) _],none,some (.exists child),[],none,false,[]⟩ =>
    guard (0 ≤ i && i ≤ 2147483647)
    let issue ← absentRange child
    return (issue.code,issue.detail)
  | _ => none

private def stockStar (q : Advanced.Query) : Bool := Id.run do
  let ⟨.select ⟨[.all none none],some (.table name none [] ns),none,[],none,false,[]⟩,
    [],false,[],none,none,[],false⟩ := q | return false
  return ns.all (· == "pg_catalog") &&
    (PgCatalogContract.relations.any (fun r => r.name == name && r.kind == "r" && !r.fields.isEmpty) ||
     SystemRelations.descriptors.any (fun r => r.name == name && r.kind == "r" && !r.fields.isEmpty))

private def cursor (cmd : CursorCommand) (source : String) (column : OutputColumn → Json) :
    Option Result := do
  let profile := CursorContract.profileName
  if let .declare d := cmd then
    guard (CursorContract.nameValid d.name)
    -- src/backend/parser/analyze.c, transformDeclareCursorStmt
    if (d.options.contains .scroll && d.options.contains .noScroll) ||
        (d.options.contains .asensitive && d.options.contains .insensitive) then
      return rejected profile "42P11" "Conflicting cursor options"
    if d.into.isSome then return rejected profile "42601" "SELECT INTO is not allowed in a cursor declaration"
    if let some issue := (absentRange d.query).orElse (fun _ => QueryLookup.refute? d.query) then
      return rejected profile issue.code issue.detail
    if let some (code,detail) := cursorInput d.query then return rejected profile code detail
    if !CursorContract.held d && (checkedSeries d.query || stockStar d.query) then
      return rejected profile "25P01" "A non-holdable cursor requires an active transaction"
  match CursorContract.check .basicV37 [] [] (some portals) cmd with
  | .ok cert =>
    let saved := match cmd with | .declare d => [(d.name, source, "")] | _ => []
    let state ← (CursorContract.encode cert.after saved column).toOption
    let result : Result := {profile, failure := none, fields := [("outputCursorState",state)]}
    return {result with conditions := result.conditions ++
      ["The portal descriptor is checked. Planner choices, row production and expression evaluation are external."]}
  | .error (.invalid d) =>
    if d.code == "cursor_transaction" then return rejected profile "25P01" d.message
    if d.code == "cursor_missing" then return rejected profile "34000" d.message
    none
  | _ => none

/-- pg_catalog contains constraints backed by indexes. Their names are
in the stock relation inventory. information_schema also contains domain
constraints and is deliberately outside this empty-name projection. -/
private def absentConstraint (r : ConstraintRef) : Bool :=
  r.database.isNone && TableNamespace.idOK r.name && r.schema.all TableNamespace.idOK &&
  (r.schema == some "public" || r.schema.any unknownSchema ||
    (r.schema.all (· == "pg_catalog") && !relationNames.contains r.name))

private def transaction (cmd : Advanced.TransactionControl) : Option Result := do
  let profile := TransactionControlContract.profileName
  let fields := if cmd matches .setConstraints .. then
    [("warnings", toJson ["SET CONSTRAINTS can only be used in transaction blocks"])] else []
  if let .setConstraints (some (first,_)) defer := cmd then
    if defer && first.database.all (· == control.database) && first.schema.all (· == "pg_catalog") &&
        first.name == "pg_class_oid_index" then
      return {rejected profile "42809" "The stock pg_class OID key is not deferrable" with fields}
    guard (first.database.all TableNamespace.idOK &&
      (first.database.any (· != control.database) || absentConstraint {first with database := none}))
  match TransactionControlContract.check [] (some control) cmd with
  | .ok c => return {profile, failure := none, fields := ("outputTransactionControl",toJson c.after) :: fields}
  | .error (.invalid d) => return {profile, failure := some d, fields}
  | _ => none

private def finish (cmd : TwoPhaseCommand) : Option Result := do
  let .finish _ _ := cmd | none
  let .error (.invalid d) := TwoPhaseContract.check .idle (some prepared) cmd | none
  return {profile := TwoPhaseContract.profileName, failure := some d
          conditions := ["A standalone command on a newly initialized primary with no prepared transactions anywhere in the cluster."]}

def check (stmt : Advanced.Statement) (source : String) (column : OutputColumn → Json) : Option Result :=
  match stmt with
  | .prepared (.prepare d) => do
    if let some _ := PreparedContract.gap? d then
      return rejected PreparedContract.profileName "42P18" "No type was determined for parameter $1"
    let c ← PreparedContract.infer? .basicV37 [] d 1024
    let saved ← (PreparedContract.encode c.checked.after [(d.name,source)] column).toOption
    return {profile := PreparedContract.profileName, failure := none,
            fields := [("outputPreparedState",saved),("inferredPosition",toJson (d.types.length + 1))],
            conditions := ["Initially empty prepared statement registry. One trailing parameter is fixed by an explicit cast."]}
  | .cursor cmd => cursor cmd source column
  | .transactionControl cmd => transaction cmd
  | .twoPhase cmd => finish cmd
  | _ => none

end SQLean.InitialCatalog.Session
