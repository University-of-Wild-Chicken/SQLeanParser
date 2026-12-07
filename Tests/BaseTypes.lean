import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.BaseTypeContract.Checker
import Tests.Support

namespace SQLean.Tests
open Advanced BaseTypeContract

example (c : BaseTypeContract.Certificate state cmd) : Transition c.before cmd c.after := c.transition

def baseTypeTests : IO Nat := do
  let ns : Namespace := ⟨"app",16384,true,false⟩
  let s : State := ⟨"postgres","sqlean_test",true,[],[ns],some "app",["app"],["test","_test"],
    ["fin","fout"],[17000],[17000,17003],[],[],[2398,2399,750,751,2400,2401,6179,3816],[]⟩
  let commands := ["CREATE TYPE app.test", "CREATE TYPE app.test (input = fin, output = fout)",
    "ALTER TYPE app.test SET (send = NONE, typmod_in = NONE)"]
  let mut state := s
  for sql in commands do
    let stmt ← expectOk sql (Advanced.parse sql)
    let .baseType c := stmt | throw (IO.userError sql)
    let rendered ← expectOk sql (Advanced.parse (Advanced.renderPostgres stmt))
    SQLean.Tests.assert (stmt == rendered) sql
    if c.edit matches .define _ then
      state := {state with routines := [⟨17001,"app","fin",[2275],17000,"f"⟩,⟨17002,"app","fout",[17000],2275,"f"⟩]}
    let ok ← expectOk sql ((check (some state) c).mapError reprStr)
    state := ok.after
  let some t := state.types.find? (·.name == "test") | throw (IO.userError "base row")
  SQLean.Tests.assert (t.defined && t.oid == 17000 && t.arrayOid == 17003 && t.input == 17001 && t.output == 17002) "in-place shell completion"
  SQLean.Tests.assert ((dependencies state t).length == 3) "type-support and namespace dependencies"
  let guest := {s with superuser := false}
  let denied := check (some guest) ⟨["test"],.shell⟩
  SQLean.Tests.assert (denied matches .error (.invalid _)) "CREATE TYPE requires superuser"
  return 6

end SQLean.Tests
