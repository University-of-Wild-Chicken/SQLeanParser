import SQLean.AdvancedParser
import SQLean.SessionGucContract.Stock

namespace SQLean.Tests.StockValues
open Advanced SessionGucContract.Stock

private def action (sql : String) : Option Action := do
  let .guc cmd ← (Advanced.parse sql).toOption | none
  return (← inspect? cmd).action

#guard action "SET work_mem TO '63kB'" = some (.refuse "22023")
#guard action "SET work_mem TO '1024 kB'" = some (.display "1MB")
#guard action "SET min_parallel_table_scan_size TO '4kB'" = some (.display "0")
#guard action "SET min_parallel_index_scan_size TO '12kB'" = some (.display "16kB")
#guard action "SET effective_cache_size TO '20kB'" = some (.display "16kB")
#guard action "SET extra_float_digits TO -15" = some (.display "-15")
#guard action "SET max_parallel_workers TO 1025" = some (.refuse "22023")
#guard action "SET vacuum_cost_delay TO 80.1" = some (.display "80100us")
#guard action "SET hash_mem_multiplier TO 1001" = some (.refuse "22023")
#guard action "SET lock_timeout TO '0.125s'" = some (.display "125ms")
#guard action "SET LOCAL client_min_messages TO debug" = some (.display "debug2")
#guard action "SET constraint_exclusion TO 1" = some (.display "on")
#guard action "SET datestyle TO German" = some (.date ⟨some "German",some "DMY"⟩)
#guard action "SET datestyle TO us, German" = some (.date ⟨some "German",some "MDY"⟩)
#guard action "SET datestyle TO European" = some (.date ⟨none,some "DMY"⟩)
#guard action "SET datestyle TO SQL, ISO" = some (.refuse "22023")
#guard action "SET search_path TO one, two" = some (.searchPath ["one","two"])
#guard action "SET search_path TO 'a,b', 'C'" = some (.searchPath ["a,b","C"])
#guard action "SET work_mem FROM CURRENT" = none
#guard action "SET work_mem TO '0100'" = none
#guard action "SET temp_buffers TO 100" = none
#guard action "SET seq_page_cost TO 0.25" = some (.display "0.25")
#guard action "SET seq_page_cost TO 0.00001" = some (.display "1e-05")
#guard action "SET cpu_tuple_cost TO 1000000" = some (.display "1e+06")
#guard action "SET statement_timeout TO '0.1min'" = some (.display "6s")

end SQLean.Tests.StockValues
