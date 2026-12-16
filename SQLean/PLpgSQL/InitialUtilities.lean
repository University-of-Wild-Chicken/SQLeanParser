import SQLean.PLpgSQL.Initial
import SQLean.InitialCatalog.Procedure

/-! First utility statement in an already compiled anonymous block.
A supplied catalog, transaction or caller is handled by the ordinary checker.
The rules below assume an empty public schema and stock pg_catalog. -/
namespace SQLean.PLpgSQL.InitialUtilities
open Advanced InitialCatalog

private def extensions : ExtensionContract.State :=
  {database := "postgres", actor := "sqlean_test", superuser := true, databaseCreate := true,
   ownedRoles := [], schemas := ["pg_catalog","public"], creationSchema := some "public",
   usableSchemas := ["pg_catalog","public"], searchPath := ["pg_catalog","public"],
   closedPackages := ["plpgsql"], packages := [], closedObjects := [], objects := [],
   installed := [⟨"plpgsql","sqlean_test","pg_catalog","1.0",false,[],
     some "PL/pgSQL procedural language",[]⟩]}

private def procedure (cmd : ProcedureCall) (localName : Option Name) : Option SelectContract.Diagnostic := do
  guard (cmd.orderBy.isEmpty && cmd.modifier == .ordinary && !cmd.variadic)
  -- No expression can fail first. An integer local has the same lookup
  -- type as a small integer literal, even when the local contains NULL.
  let args ← cmd.arguments.mapM fun e => do
    match e with
    | .literal (.int i) => guard (i ≤ 2147483647)
    | .column none n none => guard (localName == some n)
    | _ => none
    return Advanced.Expr.literal (.int 0)
  let some (d,_) := Procedure.refute? {cmd with arguments := args} | none
  guard (["postgresql.42883","postgresql.3F000"].contains d.code)
  return d

private def missing (ns : Option Name) (n : Name) : Option SelectContract.Diagnostic := do
  guard (TableNamespace.idOK n && !n.contains '.' && ns.all (· == "public") && !relationNames.contains n)
  return ⟨"postgresql.42P01",(QueryLookup.Error.noRelation n).detail⟩

private def intHeader (h : PLRoutineHeader) :=
  TableNamespace.idOK h.name && h.schema.all (· == "public") &&
  !routineNames.contains h.name && !h.replace && h.result == .scalar ⟨.int,[]⟩

private def installation : PLProgram → Bool
  | .installRoutine h (.returnValue (.binary .add (.column none n none) (.literal (.int k))) .done) .done =>
    intHeader h && n != "found" && TableNamespace.idOK n && k ≤ 2147483647 &&
    h.arguments == [⟨some n,⟨.int,[]⟩,.input⟩]
  | .installRoutine h (.installRoutine child (.returnValue (.literal (.int k)) .done) .done) .done =>
    TableNamespace.idOK h.name && h.schema.all (· == "public") && !routineNames.contains h.name &&
    !h.replace && h.result == .procedure && h.arguments.isEmpty && h.name != child.name &&
    intHeader child && child.arguments.isEmpty && k ≤ 2147483647
  | _ => false

private def utility (b : PLProgram) (reason : String) : Option (Except SelectContract.Diagnostic String) := do
  match reason,b with
  | "plpgsql_constraint", .sqlStatement (.key k) _ =>
    return .error (← missing k.table.schema k.table.name)
  | "index_environment", .sqlStatement (.index cmd) _ =>
    guard (!cmd.concurrently && !cmd.ifNotExists)
    return .error (← missing cmd.schema cmd.table)
  | "call_environment", .procedureCall cmd _ =>
    return .error (← procedure cmd none)
  | "call_environment", .declared [.scalar d] (.procedureCall cmd _) .done =>
    guard (d.type == ⟨.int,[]⟩ && !d.constant && !d.notNull && d.name != "found" &&
      d.initializer.all fun | .literal (.int k) => k ≤ 2147483647 | _ => false)
    return .error (← procedure cmd (some d.name))
  | "guc.catalog", .sqlStatement (.setting cmd) .done =>
    guard (ioSetting cmd)
    let s ← InitialCatalog.settings cmd
    let .error (.invalid d) := PLpgSQL.check .basicV37 1024 b [] {settings := some {s with phase := "active"}} | none
    guard (d.code == "postgresql.22023")
    return .error d
  | "extension.catalog", .sqlStatement (.extension ⟨"plpgsql",.create true []⟩) .done =>
    let _ ← (PLpgSQL.check .basicV37 1024 b [] {extensions := some extensions}).toOption
    return .ok "The stock plpgsql extension is installed. IF NOT EXISTS skips installation without running package scripts."
  | "plpgsql_nested_function", _ =>
    guard (installation b)
    let _ ← (PLpgSQL.check .basicV37 1024 b [] {
      registry := some {searchPath := ["pg_catalog","public"], definitions := []}
      routineCreation := some ⟨some "public",["pg_catalog","public"],["public"],false⟩}).toOption
    return .ok "The outer utility registers one routine in the empty public schema. A second declaration inside a procedure can run only when that procedure is called."
  | _,_ => none

structure Judgment (b : PLProgram) (reason : String) where
  outcome : Except SelectContract.Diagnostic String
  checked : utility b reason = some outcome

def check? (b : PLProgram) (reason : String) : Option (Judgment b reason) :=
  match h : utility b reason with
  | some answer => some ⟨answer,h⟩
  | none => none

end SQLean.PLpgSQL.InitialUtilities
