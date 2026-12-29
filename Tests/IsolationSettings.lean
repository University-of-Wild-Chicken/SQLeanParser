import SQLean.AdvancedParser
import SQLean.InitialCatalog.Settings

namespace SQLean.Tests.IsolationSettings
open Advanced SessionGucContract

private def command (sql : String) : Option GucCommand := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return cmd

private def action (sql : String) : Option Stock.Action := do
  return (← Stock.inspect? (← command sql)).action

#guard command "SET LOCAL seq_page_cost = 0.1" =
    some (.assign .localScope ["seq_page_cost"] (.values [.numeric "0.1"]))
#guard action "SET deadlock_timeout = '100s'" = some (.display "100s")
#guard action "SET deadlock_timeout = '0.001s'" = some (.display "1ms")
#guard action "SET deadlock_timeout = 0" = some (.refuse "22023")
#guard action "SET lock_timeout = 0" = some (.display "0")
#guard action "SET deadlock_timeout = '2147483.648s'" = some (.refuse "22023")
#guard action "SET deadlock_timeout = '0.01min'" = some (.display "1s")
#guard action "SET deadlock_timeout = '0.025min'" = some (.display "2s")
#guard action "SET deadlock_timeout = '0.075min'" = some (.display "4s")
#guard action "SET deadlock_timeout = '0.125h'" = some (.display "8min")
#guard action "SET deadlock_timeout = '1.4999ms'" = some (.display "2ms")
#guard action "SET deadlock_timeout = '0.5ms'" = some (.refuse "22023")
#guard action "SET deadlock_timeout = '1.5e4us'" = some (.display "15ms")
#guard action "SET deadlock_timeout = '010s'" = some (.display "8s")
#guard action "SET deadlock_timeout = '010e1s'" = some (.display "100s")
#guard action "SET deadlock_timeout = '08e-3s'" = some (.refuse "22023")
#guard action "SET deadlock_timeout = '0x10ms'" = some (.display "16ms")
#guard action "SET deadlock_timeout = '0x1d'" = some (.display "29ms")
#guard action "SET deadlock_timeout = '0x1p2s'" = some (.refuse "22023")
#guard action "SET deadlock_timeout = '0x1.8p+2s'" = some (.display "6s")
#guard action "SET random_page_cost = '1e301'" = some (.display "1e+301")
#guard action "SET random_page_cost = '1e309'" = some (.refuse "22023")
#guard action "SET random_page_cost = '1e-308'" = some (.refuse "22023")
#guard action "SET cpu_tuple_cost = '0x1p-1074'" = some (.display "4.94066e-324")
#guard action "SET track_counts TO 'of'" = some (.display "off")
#guard action "SET track_counts TO 'o'" = some (.refuse "22023")
#guard action "SET vacuum_freeze_min_age = 1000000000" = some (.display "1000000000")
#guard action "SET vacuum_multixact_freeze_min_age = 1000000001" = some (.refuse "22023")
#guard action "SET SESSION random_page_cost = 1.23000" = some (.display "1.23")
#guard action "SET LOCAL cpu_tuple_cost = 0.000123456" = some (.display "0.000123456")
#guard action "SET seq_page_cost = -0.05" = some (.refuse "22023")
#guard action "SET cpu_tuple_cost = 0.000012" = some (.display "1.2e-05")
#guard action "SET cpu_tuple_cost = 0.1234567" = some (.display "0.123457")
#guard action "SET random_page_cost = '1e-3'" = some (.display "0.001")
#guard action "SET seq_page_cost = 0.00009999995" = some (.display "0.0001")
#guard action "SET seq_page_cost = 999999.5" = some (.display "1e+06")
#guard action "SET seq_page_cost = 0.1234575" = some (.display "0.123457")
#guard action "SET seq_page_cost = '1e-300'" = some (.display "1e-300")
#guard action "SET seq_page_cost = '1e-301'" = some (.display "1e-301")
#guard action "SET seq_page_cost = '0x1p-5'" = some (.display "0.03125")
#guard action "SET deadlock_timeout FROM CURRENT" = none

private def images (active : Bool) : Option (String × String × String) := do
  let cmd ← command "SET LOCAL cpu_tuple_cost = 0.03"
  let s ← InitialCatalog.settings cmd
  let before := if active then {s with phase := "active"} else s
  let out ← (transition before cmd (if active then .supplied else .bootstrap)).toOption
  guard (legal before && legal out.state)
  let e ← out.state.entries.find? (·.name == "cpu_tuple_cost")
  return (e.current.display,e.onCommit.display,e.onRollback.display)

#guard images true = some ("0.03","0.01","0.01")
#guard images false = some ("0.01","0.01","0.01")

private def denied (sql : String) : Bool := Id.run do
  let some cmd := command sql | return false
  let some s := InitialCatalog.settings cmd | return false
  let roles := s.roles.map fun r => {r with superuser := false, parameterGrants := []}
  return transition {s with roles} cmd matches .error (.sql "42501")

-- A supplied role without SET privileges fails before value validation.
#guard denied "SET deadlock_timeout = 0"
#guard denied "SET track_counts = off"

end SQLean.Tests.IsolationSettings
