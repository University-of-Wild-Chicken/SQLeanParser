import SQLean.RoleContract.OwnerActions

namespace SQLean.Tests.RoleNumericSettings
open Advanced RoleContract

#guard numericLiteral "WORK_MEM" "10MB" == some true
#guard numericLiteral "work_mem" ".5MB" == some true
#guard numericLiteral "work_mem" "+.5MB" == some false
#guard numericLiteral "work_mem" " .5MB" == some false
#guard numericLiteral "sort_mem" "2TB" == some false
#guard numericLiteral "logical_decoding_work_mem" "65024B" == some true
#guard numericLiteral "logical_decoding_work_mem" "65023B" == some false
#guard numericLiteral "effective_cache_size" "4kB" == some false
#guard numericLiteral "backend_flush_after" "2052kB" == some true
#guard numericLiteral "backend_flush_after" "2053kB" == some false
#guard numericLiteral "vacuum_buffer_usage_limit" "0" == some true
#guard numericLiteral "vacuum_buffer_usage_limit" "127kB" == some false
#guard numericLiteral "vacuum_buffer_usage_limit" "128kB" == some true
#guard numericLiteral "temp_buffers" "796kB" == some true
#guard numericLiteral "geqo_selection_bias" "1.499999" == some false
#guard numericLiteral "recursive_worktable_factor" "0.001" == some true
#guard numericLiteral "vacuum_cost_delay" "0.101s" == some false
#guard numericLiteral "statement_timeout" "1.25s" == some true
#guard numericLiteral "geqo_effort" "011" == some true
#guard numericLiteral "geqo_effort" "08" == some false
#guard numericLiteral "work_mem" "0x200" == none
#guard numericLiteral "geqo_seed" "1.0e-1" == some true
#guard numericLiteral "statement_timeout" "1e-3s" == some true
#guard numericLiteral "statement_timeout" "2e11ms" == some false
#guard numericLiteral "work_mem" "010e1" == some true
#guard numericLiteral "geqo_seed" "1.0e-100" == none
#guard numericLiteral "max_connections" "25" == none
#guard numericLiteral "client_encoding" "UTF8" == none
#guard numericLiteral "jit" "1" == none
#guard !storedSetting "sort_mem" "512"
#guard !storedSetting "work_mem" "16kB"
#guard storedSetting "work_mem" "64kB"
#guard invalidLiteral (.set "work_mem" (some "10kB"))

private def edit (e : PersistentEdit) := (OwnerActions.setting? false e).map (·.val)
#guard edit (.set "SORT_MEM" (some "1 MB")) == some (.write "work_mem" (some "1 MB"))
#guard edit (.set "tcp_user_timeout" (some "01s")) == some (.write "tcp_user_timeout" (some "01s"))
#guard edit (.set "extra_float_digits" (some "4")) == none
#guard edit (.reset "vacuum_mem") == some (.write "maintenance_work_mem" none)
#guard edit (.fromCurrent "work_mem") == none

end SQLean.Tests.RoleNumericSettings
