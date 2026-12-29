import SQLean.RoleContract.Session

namespace SQLean.Tests.RoleSession
open RoleContract.Session

private def sample : Facts :=
  ⟨"analyst","login",[("analyst",false),("login",true),("peer",false),("pg_monitor",false)],false⟩

example : permits? sample .currentRole = some true := by decide
example : permits? sample .sessionUser = some false := by decide
#guard permits? sample (.named "peer") == some true
#guard permits? sample (.named "pg_monitor") == none
example : permits? sample .publicRole = none := by decide
#guard permits? {sample with currentUser := "login"} (.named "missing") == none
#guard permits? {sample with currentUser := "missing"} (.named "peer") == none
example : permits? {sample with currentUser := "pg_monitor"} .currentUser = some true := by decide

#guard resolve {sample with readOnly := true} (.named "absent") (.reject "42704") == .reject "25006"
#guard resolve sample .currentRole (.remaining .attributes) == .unchanged
#guard resolve sample .sessionUser (.remaining .attributes) == .reject "42501"

end SQLean.Tests.RoleSession
