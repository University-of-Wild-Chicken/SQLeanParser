import SQLean.AdvancedParser
import SQLean.RoleContract.SessionActions

namespace SQLean.Tests.RoleAttributeActions
open Advanced RoleContract RoleContract.SessionActions

private def anonymous (sql : String) : Option SelfEdit := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let initial ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← self? cmd initial.raw).val

#guard anonymous "ALTER ROLE CURRENT_USER PASSWORD 'sample'" == some .setPassword
#guard anonymous "ALTER USER CURRENT_ROLE ENCRYPTED PASSWORD 'sample'" == some .setPassword
#guard anonymous "ALTER ROLE CURRENT_ROLE PASSWORD ''" == some .clearPassword
#guard anonymous "ALTER USER CURRENT_USER ENCRYPTED PASSWORD NULL" == none
#guard anonymous "ALTER USER CURRENT_USER UNENCRYPTED PASSWORD 'sample'" == none
#guard anonymous "ALTER ROLE CURRENT_USER PASSWORD 'SCRAM-SHA-256$sample'" == none
#guard anonymous "ALTER ROLE CURRENT_USER PASSWORD 'md5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'" == none
#guard anonymous "ALTER ROLE CURRENT_USER PASSWORD 'sample' NOLOGIN" == none
#guard anonymous "ALTER ROLE CURRENT_USER PASSWORD 'a' PASSWORD 'b'" == none
#guard anonymous "ALTER ROLE SESSION_USER PASSWORD 'sample'" == none
#guard anonymous "ALTER ROLE \"current_role\" PASSWORD 'sample'" == none
#guard anonymous "CREATE ROLE actor PASSWORD 'sample'" == none

private def client : Session.Facts := ⟨"client","mgr",[("mgr",true),("client",false),("peer",false)],false⟩
private def session (sql : String) (user := client) : Option OwnerActions.Answer := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let initial ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← SessionActions.check? none user cmd initial.raw).val

#guard session "ALTER ROLE client PASSWORD 'sample'" == some (.update (.setPassword "client"))
#guard session "ALTER USER client PASSWORD NULL" == some (.update (.clearPassword "client"))
#guard session "ALTER ROLE peer PASSWORD 'sample'" == none
#guard session "ALTER USER SESSION_USER PASSWORD 'sample'" == none
#guard session "ALTER USER SESSION_USER PASSWORD 'sample'" {client with sessionUser := "client"} ==
  some (.update (.setPassword "client"))
#guard session "ALTER ROLE client PASSWORD 'sample'" {client with readOnly := true} == none
#guard session "ALTER ROLE peer PASSWORD 'sample'" {client with currentUser := "mgr"} ==
  some (.update (.setPassword "peer"))
#guard session "ALTER ROLE unseen PASSWORD 'sample'" {client with currentUser := "mgr"} == none
#guard session "ALTER ROLE client PASSWORD 'SCRAM-SHA-256$sample'" {client with currentUser := "mgr"} == none

#guard anonymous "ALTER USER CURRENT_ROLE SET enable_tidscan = 'YeS'" ==
  some (.setting (.write "enable_tidscan" "YeS"))
#guard anonymous "ALTER ROLE CURRENT_ROLE RESET \"ENABLE_GATHERMERGE\"" ==
  some (.setting (.write "enable_gathermerge" none))
#guard anonymous "ALTER ROLE CURRENT_USER SET enable_async_append TO DEFAULT" ==
  some (.setting (.write "enable_async_append" none))
#guard anonymous "ALTER ROLE CURRENT_USER SET enable_custom_flag TO OFF" == none
#guard anonymous "ALTER ROLE CURRENT_USER SET enable_sort FROM CURRENT" == none
#guard anonymous "ALTER ROLE CURRENT_USER SET enable_sort TO 'o'" == none
#guard session "ALTER ROLE ALL SET enable_sort TO OFF" == some (.reject "42501")
#guard session "ALTER ROLE ALL SET enable_sort TO 'OfF'" {client with currentUser := "mgr"} ==
  some (.update (.setting none none (.write "enable_sort" "OfF")))

end SQLean.Tests.RoleAttributeActions
