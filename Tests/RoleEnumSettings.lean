import SQLean.RoleContract.OwnerActions

namespace SQLean.Tests.RoleEnumSettings
open Advanced RoleContract

#guard roleEnums.length == 16
#guard enumLiteral "IntervalStyle" "POSTGRES_VERBOSE" == some true
#guard enumLiteral "backslash_quote" "YeS" == some true
#guard enumLiteral "backslash_quote" "Y" == some false
#guard enumLiteral "synchronous_commit" "remote_write" == some true
#guard enumLiteral "client_min_messages" "INFO" == some true
#guard enumLiteral "transaction_isolation" "serializable" == none
#guard enumLiteral "log_min_messages" "debug" == none
#guard invalidLiteral (.set "xmloption" (some "xml")) == true
#guard !invalidLiteral (.set "unknown" (some "bad"))
#guard storedSetting "IntervalStyle" "ISO_8601"
#guard !storedSetting "intervalstyle" "ISO_8601"
#guard !storedSetting "IntervalStyle" "bogus"
#guard resettable "DateSTYLE" && resettable "TIMEZONE" && resettable "WORK_MEM"
#guard !resettable "transaction_isolation" && !resettable "transaction_read_only" &&
  !resettable "transaction_deferrable" && !resettable "log_min_messages"

private def edit (e : PersistentEdit) := (OwnerActions.setting? false e).map (·.val)
#guard edit (.set "INTERVALSTYLE" (some "SQL_STANDARD")) ==
  some (.write "IntervalStyle" (some "SQL_STANDARD"))
#guard edit (.set "client_min_messages" (some "DeBuG")) ==
  some (.write "client_min_messages" (some "DeBuG"))
#guard edit (.set "timezone" none) == some (.write "TimeZone" none)
#guard edit (.reset "DATEstyle") == some (.write "DateStyle" none)
#guard edit (.reset "work_mem") == some (.write "work_mem" none)
#guard edit (.fromCurrent "xmloption") == none

end SQLean.Tests.RoleEnumSettings
