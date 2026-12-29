import SQLean.AdvancedParser
import SQLean.InitialCatalog.RoleSettingsAnalysis

namespace SQLean.Tests.RoleSettingsAnalysis
open Advanced InitialCatalog.RoleSettingsAnalysis

private def stock := "{\"tables\":[]}"
private def prior := "role.catalog"

private def analyze (sql : String) (schema := stock) (reason := prior) : Option Outcome := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  return (← check? schema reason cmd).outcome

private def self (name value : String) : Option Outcome :=
  some (.store ⟨some "sqlean_test",none,name,value⟩)

#guard analyze "ALTER ROLE CURRENT_USER SET application_name FROM CURRENT" == self "application_name" ""
#guard analyze "ALTER ROLE CURRENT_ROLE SET work_mem FROM CURRENT" == self "work_mem" "4MB"
#guard analyze "ALTER USER SESSION_USER SET sort_mem FROM CURRENT" == self "work_mem" "4MB"
#guard analyze "ALTER ROLE CURRENT_USER SET xmloption FROM CURRENT" == self "xmloption" "content"
#guard analyze "ALTER ROLE CURRENT_USER SET enable_seqscan FROM CURRENT" == self "enable_seqscan" "on"
#guard analyze "ALTER ROLE sqlean_test SET client_encoding FROM CURRENT" == self "client_encoding" "UTF8"
#guard analyze "ALTER ROLE sqlean_test SET role TO absent_user" == self "role" "absent_user"
#guard analyze "ALTER ROLE CURRENT_USER SET absent_setting TO 'x'" == some (.error "42704")
#guard analyze "ALTER ROLE ALL IN DATABASE postgres SET client_encoding TO 'UTF8'" ==
  some (.store ⟨none,some "postgres","client_encoding","UTF8"⟩)
#guard analyze "ALTER USER ALL SET client_encoding TO 'LATIN1'" ==
  some (.store ⟨none,none,"client_encoding","LATIN1"⟩)
#guard analyze "ALTER ROLE ALL SET client_encoding TO 'MULE_INTERNAL'" == some (.error "0A000")
#guard analyze "ALTER ROLE CURRENT_ROLE RESET bogus" == some .reset
#guard analyze "ALTER ROLE CURRENT_USER RESET log_min_messages" == some .reset
#guard analyze "ALTER ROLE CURRENT_USER SET work_mem TO '0x800'" == self "work_mem" "0x800"
#guard analyze "ALTER ROLE CURRENT_USER SET work_mem TO '0x3f'" == some (.error "22023")
#guard analyze "ALTER ROLE CURRENT_USER SET random_page_cost TO '1.2e300'" == self "random_page_cost" "1.2e300"
#guard analyze "ALTER ROLE CURRENT_USER SET random_page_cost TO '-1.2e300'" == some (.error "22023")
#guard analyze "ALTER USER CURRENT_USER SET extra_float_digits TO '0.0000001'" == self "extra_float_digits" "0.0000001"
#guard numeric? "extra_float_digits" "3.49999999" == some true
#guard numeric? "extra_float_digits" "3.5" == some false
#guard numeric? "extra_float_digits" "3.499999999999999999" == some false
#guard numeric? "work_mem" "0x80000000" == some false
#guard numeric? "work_mem" "0x40" == some true
#guard (numeric? "work_mem" "0x40p1").isNone
#guard (numeric? "work_mem" "064").isNone
#guard (numeric? "random_page_cost" "1e309").isNone
#guard (numeric? "random_page_cost" "1e-318").isNone
#guard analyze "ALTER ROLE z VALID UNTIL '2024-02-29 00:00:00+00'" == some (.error "42704")
#guard analyze "ALTER ROLE CURRENT_USER PASSWORD 'example' PASSWORD NULL" == some (.error "42601")
#guard analyze "ALTER USER CURRENT_ROLE ENCRYPTED PASSWORD 'md5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'" == some .credential
#guard analyze "ALTER ROLE CURRENT_USER PASSWORD 'SCRAM-SHA-256$sample'" == some .credential
#guard (analyze "ALTER ROLE CURRENT_USER SET work_mem FROM CURRENT" "{\"tables\":[],\"sessionSettings\":{}}").isNone
#guard (analyze "ALTER ROLE CURRENT_USER SET work_mem FROM CURRENT" "{\"tables\":[{}]}").isNone
#guard (analyze "ALTER ROLE CURRENT_USER SET work_mem FROM CURRENT" stock "role.parameter").isNone
#guard (analyze "ALTER ROLE ALL IN DATABASE missing RESET work_mem").isNone
#guard (analyze "ALTER ROLE unknown_user SET work_mem FROM CURRENT").isNone
#guard (analyze "ALTER ROLE CURRENT_USER SET extension.option TO 'x'").isNone

end SQLean.Tests.RoleSettingsAnalysis
