import SQLean.AdvancedParser
import SQLean.RoleContract.SessionActions

namespace SQLean.Tests.SessionActions
open Advanced RoleContract RoleContract.SessionActions

private def selfAction (sql : String) : Option SelfEdit := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let initial ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← self? cmd initial.raw).val

#guard selfAction "ALTER USER CURRENT_ROLE SET NAMES" == some (.setting .clearEncoding)
#guard selfAction "ALTER ROLE CURRENT_USER SET NAMES DEFAULT" == some (.setting .clearEncoding)
#guard selfAction "ALTER ROLE CURRENT_USER RESET application_name" ==
  some (.setting (.write "application_name" none))
#guard selfAction "ALTER ROLE CURRENT_ROLE SET enable_seqscan = 'YeS'" ==
  some (.setting (.write "enable_seqscan" "YeS"))
#guard selfAction "ALTER USER CURRENT_ROLE PASSWORD NULL" == some .clearPassword
#guard selfAction "ALTER USER \"current_role\" PASSWORD NULL" == none
#guard selfAction "ALTER USER SESSION_USER SET NAMES" == none
#guard selfAction "ALTER ROLE CURRENT_ROLE IN DATABASE shop SET NAMES" == none
#guard selfAction "ALTER ROLE CURRENT_USER SET NAMES 'UTF8'" == some (.setting (.write "client_encoding" "UTF8"))
#guard selfAction "ALTER ROLE CURRENT_USER RESET ALL" == none
#guard selfAction "ALTER ROLE CURRENT_USER SET enable_seqscan FROM CURRENT" == none
#guard selfAction "ALTER ROLE CURRENT_ROLE INHERIT" == none

private def names : SchemaContract.Context := ⟨["client","mgr","peer"],"mgr","mgr",true,["mgr"],[]⟩
private def mgr : Session.Facts := ⟨"mgr","mgr",[("mgr",true),("client",false)],false⟩
private def client := {mgr with currentUser := "client"}

private def session (sql : String) (user := mgr) (schema : Option SchemaContract.Context := none) :
    Option OwnerActions.Answer := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let initial ← Prerequisites.check? ⟨schema,none⟩ cmd
  return (← SessionActions.check? schema user cmd initial.raw).val

#guard session "ALTER ROLE client CONNECTION LIMIT 3" == some (.update (.limit "client" 3))
#guard session "ALTER ROLE client CONNECTION LIMIT 3" client == some (.reject "42501")
#guard session "ALTER ROLE CURRENT_ROLE PASSWORD NULL" client == some (.update (.clearPassword "client"))
#guard session "ALTER ROLE CURRENT_USER NOLOGIN" client == some (.reject "42501")
#guard session "ALTER ROLE SESSION_USER NOLOGIN" client == none
#guard session "ALTER ROLE SESSION_USER NOLOGIN" == some (.update (.flags "mgr" [(.login,false)]))
#guard session "ALTER ROLE CURRENT_ROLE RESET ALL" == some (.update (.setting "mgr" none .clearAll))
#guard session "ALTER ROLE CURRENT_ROLE RESET ALL" client == none
#guard session "ALTER ROLE CURRENT_ROLE IN DATABASE shop SET NAMES" == none
#guard session "ALTER ROLE CURRENT_ROLE CONNECTION LIMIT -2" client == none
#guard session "ALTER ROLE CURRENT_ROLE INHERIT NOINHERIT" client == none
#guard session "DROP ROLE CURRENT_ROLE" == some (.reject "22023")
#guard session "CREATE GROUP fresh" mgr names == some (.update (.create .group "fresh"))
#guard session "CREATE GROUP peer" mgr names == none
#guard session "CREATE GROUP fresh" == none
#guard session "DROP USER IF EXISTS fresh" mgr names == some (.update .unchanged)
#guard session "ALTER ROLE CURRENT_ROLE SET NAMES" {mgr with readOnly := true} == none

end SQLean.Tests.SessionActions
