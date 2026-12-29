import SQLean.SelectContract.Checker
import SQLean.DDLContract.Spec
import SQLean.InitialCatalog.Relations
import SQLean.InitialCatalog.Routines
import SQLean.InitialCatalog.Types

namespace SQLean.StoredTransform
open Advanced SelectContract

def userField (name : Name) := DDLContract.userColumn name && name != "oid"

/-- Optional database-wide name projections for a finite set of spellings.
An occurrence supplies no signature, operator family or coercion evidence.
Classes retain their namespace because a key may name it explicitly. -/
structure Names where
  database : Name
  namespaces : List Name
  usableSchemas : List Name
  closedNames : List Name
  routines : List Name
  types : List Name
  relations : List Name
  collations : List Name
  btreeClasses : List (Name × Name)
  deriving Repr, BEq

def Names.legal (s : Names) (tables : Catalog) : Bool :=
  DDLContract.exactName s.database && s.namespaces.Nodup && s.namespaces.all DDLContract.exactName &&
  s.namespaces.contains "pg_catalog" && s.usableSchemas.Nodup && s.usableSchemas.all s.namespaces.contains &&
  s.closedNames.Nodup && s.closedNames.all DDLContract.exactName &&
  [s.routines,s.types,s.relations,s.collations].all (fun ns => ns.Nodup && ns.all s.closedNames.contains) &&
  s.btreeClasses.Nodup && s.btreeClasses.all (fun (ns,n) => s.namespaces.contains ns && s.closedNames.contains n) &&
  tables.all (fun t => t.schema.all s.namespaces.contains &&
    (!s.closedNames.contains t.name || (s.relations.contains t.name && s.types.contains t.name))) &&
  s.closedNames.all (fun n => (!InitialCatalog.routineNames.contains n || s.routines.contains n) &&
    (!InitialCatalog.catalogNames.contains n || s.types.contains n) &&
    (!InitialCatalog.relationNames.contains n || s.relations.contains n) &&
    (!["C","POSIX","default"].contains n || s.collations.contains n))

def Names.missing (s : Names) (catalog : Names → List Name) (n : Name) :=
  s.closedNames.contains n && !(catalog s).contains n

theorem Names.missing_excludes {s : Names} (h : s.missing catalog n = true) :
    n ∈ s.closedNames ∧ n ∉ catalog s := by
  simpa [missing] using h

/-- A qualified lookup must resolve its schema before testing the class.
Defer pg_temp and inaccessible namespaces. -/
def Names.classFailure (s : Names) : List Name → Option String
  | [n] => if s.closedNames.contains n && !s.btreeClasses.any (·.2 == n) then some "42704" else none
  | [sc,n] =>
    if sc == "pg_temp" then none
    else if !s.namespaces.contains sc then some "3F000"
    else if s.usableSchemas.contains sc && s.closedNames.contains n && !s.btreeClasses.contains (sc,n) then
      some "42704"
    else none
  | _ => none

private def stockCast (t : DataType) : Except Unit Unit :=
  if t.modifiers.isEmpty && (t.name matches .int | .smallInt | .bigInt | .bool | .text) then pure ()
  else throw ()

/-- Transform only expressions at this phase. PostgreSQL defers lookup
of unparenthesized key names and does not transform INCLUDE expressions. -/
def check (profile : Profile) (scope : Scope) (fuel : Nat) (e : Advanced.Expr)
    (names : Option Names) (predicate := false) : Except Failure Unit := do
  match DDLContract.firstInput stockCast () fuel e with
  | .ok .sublink => throw (invalid "postgresql.0A000" "Subqueries are not permitted in this stored expression")
  | .ok .defaultMarker => throw (invalid "postgresql.42601" "DEFAULT cannot be a stored expression")
  | .ok (.column none n none) =>
    if userField n && !scope.output.any (·.name == n) then
      if scope.relations.any (·.name == n) then
        throw (unsupported "stored.whole_row" "A whole-row reference requires a composite type")
      throw (invalid "postgresql.42703" "No such column in this stored expression")
  | _ => pure ()
  match e with
  | .countAll | .binary _ .countAll _ =>
    throw (invalid "postgresql.42803" "Aggregates are not permitted in this stored expression")
  | .rowNumber .. =>
    throw (invalid "postgresql.42P20" "Window functions are not permitted in this stored expression")
  | _ => pure ()
  if let some s := names then
    match e with
    | .call [n] [] =>
      if s.missing Names.routines n then
        throw (invalid "postgresql.42883" "No routine with the specified name exists")
    | .cast _ ⟨.named none n,[]⟩ =>
      if s.missing Names.types n then
        throw (invalid "postgresql.42704" "The specified cast target does not exist")
    | _ => pure ()
  let r ← checkStoredItems fuel profile scope [.expression e none]
  if predicate && !r.output.all (·.type.base == .bool) then
    if e matches .null | .literal (.text _) then
      throw (unsupported "stored.predicate" "Contextual boolean input is required here")
    throw (invalid "postgresql.42804" "The index predicate must produce boolean values")

end SQLean.StoredTransform
