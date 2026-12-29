import SQLean.InitialCatalog.StandaloneUtility
import SQLean.InitialCatalog.EarlyUtility
import SQLean.CollationVersionContract.Checker
import SQLean.WrittenDomainContract.Transitions

/-!
Additional consequences of a standalone PostgreSQL 16.15 namespace.
A compact table argument supplies no role, tablespace, type or collation
inventory. Record the additional premises separately, and keep the
unresolved general contract available to callers with different facts.
-/
namespace SQLean.InitialCatalog.UtilityNamespace
open Advanced
open Lean (Json toJson)

namespace Refresh
open CollationVersionContract

/-- Only the default collation is projected. No absence of any other row
in an existing namespace may be inferred from this projection. -/
def databaseDefault : Row :=
  ⟨100,"pg_catalog","default","sqlean_test",none,"d",none,none,false⟩

def projection : State :=
  ⟨"postgres","UTF8",true,["sqlean_test"],schemas,schemas,["pg_catalog","public"],[databaseDefault]⟩

inductive Blocked (ref : ConstraintRef) : String → Prop where
  | absentSchema (absent : ref.schema.any unknownSchema = true)
      (unresolved : resolve projection ref = none) : Blocked ref "3F000"
  | reserved (resolved : resolve projection ref = some databaseDefault) : Blocked ref "XX000"

/-- A successful version update must select an ordinary row. Neither a
namespace miss nor OID 100 permits even a change to the same version. -/
theorem Blocked.noRefresh {ref code} (bad : Blocked ref code) :
    ¬ Nonempty (Certificate (some projection) ref) := by
  rintro ⟨cert⟩
  have resolved := cert.resolved
  rw [← Option.some.inj cert.supplied] at resolved
  cases bad with
  | absentSchema _ missing => rw [missing] at resolved; contradiction
  | reserved selected =>
    have same := Option.some.inj (resolved.symm.trans selected)
    exact cert.ordinary (congrArg Row.oid same)

def blocked? (ref : ConstraintRef) : Option {code // Blocked ref code} := do
  guard (ref.database.all (· == projection.database) && ref.schema.all TableNamespace.idOK &&
    TableNamespace.idOK ref.name)
  if absent : ref.schema.any unknownSchema then
    if h : resolve projection ref = none then return ⟨_,.absentSchema absent h⟩
  if selected : resolve projection ref = some databaseDefault then return ⟨_,.reserved selected⟩
  none

end Refresh

/-- Check named owners before removing the filter. Once source and
destination coincide, selection of resident objects is unnecessary.
This equation holds with arbitrary relations and dependencies. -/
def move (kind : RelationCommandKind) (owners : List SchemaRole) (nowait : Bool) : RelationAlteration :=
  ⟨kind,.allInTablespace "pg_default" owners "pg_default" nowait⟩

open RelationAlterContract in
theorem sameSpace (kind : RelationCommandKind) (nowait : Bool) (s : State)
    (wf : legal s = true) (present : s.tablespaces.contains "pg_default" = true)
    (defaultSpace : s.defaultSpace = "pg_default") :
    Transition s (move kind [] nowait) s := by
  refine ⟨wf,?_,wf,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have member : "pg_default" ∈ s.tablespaces := by simpa using present
  simp [evaluate,move,ConstraintActions.relation,wf,member,defaultSpace]
  rfl

namespace Domain
open WrittenDomainContract

def applicable (cmd : WrittenDomain) : Bool :=
  match cmd.path,cmd.edit with
  | ["pg_catalog",_], .create (.named t) [] => !t.setOf
  | _,_ => false

/-- The projected inventory closes the requested domain, its implicit
array and the base name. An occupied implicit array may require a rename,
in which case the general checker can still leave the command open. -/
inductive Outcome (s : State) (d : WrittenDomain) where
  | applied (cert : Certificate s d) (row : Entry)
      (only : cert.after.domains = [row])
      (target : row.id.schema = "pg_catalog")
      (linked : cert.after.types.any (fun t =>
        t.id == row.id && t.array == some (TypeDefinitionContract.arrayId row.id)) = true)
  | refused (code : String) (consistent : legal s = true)
      (first : evaluate s d = .error (.rejected code))
      (impossible : ¬ ∃ after, Transition s d after)

def decide? (s : State) (d : WrittenDomain) : Option (Outcome s d) := do
  match decideDomain s d with
  | .accepted cert =>
    match only : cert.after.domains with
    | [row] =>
      if target : row.id.schema = "pg_catalog" then
        if linked : cert.after.types.any (fun t =>
            t.id == row.id && t.array == some (TypeDefinitionContract.arrayId row.id)) then
          return .applied cert row only target linked
      none
    | _ => none
  | .rejected code wf failed impossible => return .refused code wf failed impossible
  | .uncovered _ => none

def Outcome.result {s d} : Outcome s d → Except String State
  | .applied cert .. => .ok cert.after
  | .refused code .. => .error code

theorem Outcome.unique {s d} (a b : Outcome s d) : a.result = b.result := by
  cases a with
  | applied cert _ _ _ _ =>
    cases b with
    | applied other _ _ _ _ => exact congrArg Except.ok (Transitions.unique cert other)
    | refused _ _ _ impossible => exact False.elim (impossible ⟨_,cert.valid⟩)
  | refused _ _ failed impossible =>
    cases b with
    | applied cert _ _ _ _ => exact False.elim (impossible ⟨_,cert.valid⟩)
    | refused _ _ other _ =>
      have same := Issue.rejected.inj (Except.error.inj (failed.symm.trans other))
      exact congrArg Except.error same

end Domain

inductive Judgment : Advanced.Statement → Type where
  | collation (ref : ConstraintRef) (code : String)
      (blocked : Refresh.Blocked ref code)
      (agrees : (EarlyUtility.refute? (.refreshCollation ref)).map Subtype.val = some code) :
      Judgment (.refreshCollation ref)
  | tablespace (kind : RelationCommandKind) (owners : List SchemaRole) (nowait : Bool)
      (resolved : Administration.evaluate (.relationAlteration (move kind owners nowait)) =
        some (.ok (.maintenance "move all (same tablespace)" "pg_default")))
      (identity : ∀ s, RelationAlterContract.legal s = true →
        s.tablespaces.contains "pg_default" = true → s.defaultSpace = "pg_default" →
        RelationAlterContract.Transition s (move kind [] nowait) s) :
      Judgment (.relationAlteration (move kind owners nowait))
  | domain (stmt : Advanced.Statement) (cmd : WrittenDomain)
      (decoded : WrittenDomainContract.Transitions.command stmt = some cmd)
      (form : Domain.applicable cmd = true) (before : WrittenDomainContract.State)
      (stock : Definitions.domainState cmd = some before) (outcome : Domain.Outcome before cmd) :
      Judgment stmt

private def judge? (reason : String) (stmt : Advanced.Statement) : Option (Judgment stmt) :=
  match stmt with
  | .refreshCollation ref => do
    guard (reason == "collation_version.state")
    let ⟨code,blocked⟩ ← Refresh.blocked? ref
    if agrees : (EarlyUtility.refute? (.refreshCollation ref)).map Subtype.val = some code then
      return .collation ref code blocked agrees
    none
  | .relationAlteration ⟨kind,.allInTablespace "pg_default" owners "pg_default" nowait⟩ => do
    guard (reason == "relation_alter.catalog")
    match h : Administration.evaluate (.relationAlteration (move kind owners nowait)) with
    | some (.ok (.maintenance "move all (same tablespace)" "pg_default")) =>
      return .tablespace kind owners nowait h (sameSpace kind nowait)
    | _ => none
  | other => do
    guard (reason == "type_definition.catalog" || reason == "domain.catalog")
    match decoded : WrittenDomainContract.Transitions.command other with
    | some cmd =>
      if form : Domain.applicable cmd then
        match stock : Definitions.domainState cmd with
        | some before => return .domain other cmd decoded form before stock (← Domain.decide? before cmd)
        | none => none
      else none
    | none => none

structure Certificate (source : String) (stmt : Advanced.Statement) where
  compact : StandaloneUtility.accepts source = true
  judgment : Judgment stmt

def check? (source reason : String) (stmt : Advanced.Statement) : Option (Certificate source stmt) := do
  guard (["type_definition.catalog","domain.catalog","collation_version.state","relation_alter.catalog"].contains reason)
  if compact : StandaloneUtility.accepts source then
    return ⟨compact,← judge? reason stmt⟩
  none

variable {source : String} {stmt : Advanced.Statement}

def Certificate.issue (c : Certificate source stmt) : Option String :=
  match c.judgment with
  | .collation _ code .. => some code
  | .tablespace .. => none
  | .domain _ _ _ _ _ _ result => match result.result with
    | .error code => some code
    | .ok _ => none

def Certificate.unchanged (c : Certificate source stmt) := c.judgment matches .tablespace ..

def Certificate.conditions (c : Certificate source stmt) : List String :=
  match c.judgment with
  | .collation .. => [
      "PostgreSQL 16.15, UTF8 database postgres, bootstrap superuser and stock schemas. No additional namespaces or temporary schema. pg_catalog precedes the empty public schema and owns the database default collation at OID 100."]
  | .tablespace .. => [
      "PostgreSQL 16.15, bootstrap superuser sqlean_test with stock roles. The database default tablespace is pg_default. Both tablespace references and every named owner resolve before the no-op. No concurrent DDL or event triggers."]
  | .domain .. => Definitions.conditions ++ [
      "The bootstrap actor has CREATE in pg_catalog. Stock type and array names are checked there before the base type is resolved. The successor projects the closed names only."]

def Certificate.json (c : Certificate source stmt) : Json :=
  let fields : List (String × Json) := match c.judgment with
    | .collation ref code .. =>
      [("kind","collation"),("database","postgres"),("schema",toJson ref.schema),("name",toJson ref.name),
       ("oid",if code == "XX000" then toJson 100 else .null)]
    | .tablespace _ owners nowait .. =>
      [("kind","tablespace"),("source","pg_default"),("target","pg_default"),
       ("ownerCount",toJson owners.length),("nowait",toJson nowait),("moved",toJson (0 : Nat))]
    | .domain _ cmd _ _ _ _ result =>
      [("kind","domain"),("path",toJson cmd.path),("after",toJson result.result.toOption)]
  Json.mkObj (("sqlstate",toJson c.issue) :: fields)

end SQLean.InitialCatalog.UtilityNamespace
