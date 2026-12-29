import SQLean.AdvancedParser
import SQLean.SessionGucContract.Stock
import SQLean.RoleContract.OwnerActions

namespace SQLean.Tests.TimeZoneOffsets
open Advanced SessionGucContract.Stock RoleContract

private def action (sql : String) : Option Action := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return (← inspect? cmd).action

#guard action "SET LOCAL TIME ZONE '-0.0'" = some (.display "<+00>-00")
#guard action "SET TIME ZONE -1.13" = some (.display "<-01:07:47>+01:07:47")
#guard action "SET SESSION TimeZone TO ' +01.13'" = some (.display "<+01:07:47>-01:07:47")
#guard action "SET TIME ZONE '.0002777777777'" = some (.display "<+00>-00")
#guard action "SET TIME ZONE '.0002777777778'" = some (.display "<+00:00:01>-00:00:01")
#guard action "SET TIME ZONE '01.2e1'" = some (.display "<+12>-12")
#guard action "SET TIME ZONE 167.99999" = some (.display "<+167:59:59>-167:59:59")
#guard action "SET TIME ZONE '-168'" = some (.refuse "22023")
#guard action "SET TIME ZONE 'UTC+2'" = none
#guard action "SET TIME ZONE '1.2 '" = none
#guard action "SET TIME ZONE '+04:30'" = none
#guard action "SET TIME ZONE '1e999999999'" = none
#guard action "SET TIME ZONE '1e-101'" = none
#guard action "SET TIME ZONE '1e-'" = none
#guard numericLiteral "TIMEZONE" "1.13" == some true
#guard numericLiteral "TimeZone" "168" == some false
#guard numericLiteral "timezone" "America/New_York" == none
#guard (OwnerActions.setting? false (.set "TIMEZONE" (some "01.13"))).map (·.val) ==
  some (.write "TimeZone" (some "01.13"))

#guard (OwnerActions.setting? false (.configuration (.special .implicit
  (.timeZone (.value (.text "-0.0")))))).map (·.val) == some (.write "TimeZone" (some "-0.0"))
#guard (OwnerActions.setting? false (.configuration (.special .implicit
  (.timeZone .localZone)))).map (·.val) == some (.write "TimeZone" none)
#guard invalidLiteral (.configuration (.special .implicit (.timeZone (.value (.integer 168)))))

example (h : TimeZoneOffset.decimal? v = some (negative,m)) :
    TimeZoneOffset.read? v = some (.error "22023") ↔ 168 ≤ m.seconds / 3600 := by
  simp [TimeZoneOffset.read?,h,TimeZoneOffset.check_rejected]

end SQLean.Tests.TimeZoneOffsets
