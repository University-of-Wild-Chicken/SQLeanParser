import SQLean.TransactionControl.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced TransactionControlContract

private def control (sql : String) : IO Advanced.TransactionControl := do
  let .transactionControl c ← expectOk sql (Advanced.parse sql) | throw (IO.userError sql)
  return c

def transactionControlTests : IO Unit := do
  let catalog : Catalog := [{schema := some "public", name := "logs", columns := []}]
  let id : TableId := ⟨"public", "logs"⟩
  let t : TableAccess := ⟨id, [.insert], [], []⟩
  let fk : Timing := ⟨id,"fk",.foreignKey,true,false,false,false⟩
  let c : Timing := ⟨id,"positive",.check,false,false,false,false⟩
  let s : State := ⟨.active, "db", ["public"], ["public"], [t], [fk,c], [], []⟩
  let run := fun (state : State) (sql : String) => do
    let cmd ← control sql
    SQLean.Tests.assert ((← control (renderPostgres (.transactionControl cmd))) == cmd) sql
    expectError sql (Advanced.parseSQLite sql)
    return (← expectOk sql ((TransactionControlContract.check catalog (some state) cmd).mapError reprStr)).after
  let locked ← run s "LOCK TABLE ONLY (db.public.logs), logs * IN ROW EXCLUSIVE MODE NOWAIT"
  SQLean.Tests.assert (locked.relations.map (·.held) == [[.rowExclusive]]) "one physical object, repeated targets"
  let again ← run locked "LOCK logs IN ROW EXCLUSIVE MODE"
  SQLean.Tests.assert (again == locked) "repeated lock"
  let allD ← run s "SET CONSTRAINTS ALL DEFERRED"
  SQLean.Tests.assert (allD.constraints.map (·.deferred) == [true,false]) "only deferrable constraints changed"
  let explicit ← run allD "SET CONSTRAINTS db.public.fk, fk IMMEDIATE"
  SQLean.Tests.assert (explicit == s) "explicit immediate restored state"
  let idle := {s with transaction := .idle}
  SQLean.Tests.assert ((← run idle "SET CONSTRAINTS fk DEFERRED") == idle) "outside transaction"
  let conflict := {s with relations := [{t with others := [.accessExclusive]}]}
  let pending := {allD with constraints := [{fk with deferred := true, pending := true},c]}
  for (state,sql,code) in [(s,"LOCK logs IN SHARE MODE", "postgresql.42501"), (idle,"LOCK logs","postgresql.25P01"),
      (s,"LOCK missing","postgresql.42P01"), (s,"LOCK other.public.logs","postgresql.0A000"),
      (conflict,"LOCK logs IN ACCESS SHARE MODE NOWAIT","postgresql.55P03"), (conflict,"LOCK logs IN ROW SHARE MODE","lock_wait"),
      (s,"SET CONSTRAINTS positive DEFERRED","postgresql.42809"), (s,"SET CONSTRAINTS missing IMMEDIATE","postgresql.42704"),
      (s,"SET CONSTRAINTS bad.fk DEFERRED","postgresql.3F000"), (pending,"SET CONSTRAINTS ALL IMMEDIATE","pending_constraint_events"),
      ({s with transaction := .failed},"SET CONSTRAINTS ALL IMMEDIATE","postgresql.25P02")] do
    let cmd ← control sql
    match TransactionControlContract.check catalog (some state) cmd with
    | .error (.unsupported d) | .error (.invalid d) => SQLean.Tests.assert (d.code == code) sql
    | _ => throw (IO.userError sql)

end SQLean.Tests
