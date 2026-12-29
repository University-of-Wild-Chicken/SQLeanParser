import SQLean.AdvancedParser
import SQLean.RoleContract.DatabaseActions

namespace SQLean.Tests.DatabaseActions
open Advanced RoleContract RoleContract.DatabaseActions RoleContract.OwnerActions

private def owner (inherited : Bool) : Owners.Inventory :=
  {database := "shop", actor := "clerk", sessionUser := "clerk"
   roles := [⟨"clerk",false,true,true,true,[],[]⟩,⟨"mgr",false,inherited,true,false,[],[]⟩]
   searchPath := [], usableSchemas := []
   objects := [⟨"pg_database",500,none,"shop","mgr","",[],none,none,none,false,false,none,false,false⟩]
   closedNames? := some [("pg_database","gone")]}

private def allRoles (q : String) (data : Owners.Inventory) : Option Answer := do
  let .roleDDL cmd ← (Advanced.parse q).toOption | none
  let init ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← DatabaseActions.check? data cmd init.raw).val

private def implicit (q : String) : Option Change := do
  let .roleDDL cmd ← (Advanced.parse q).toOption | none
  let init ← Prerequisites.check? ⟨none,none⟩ cmd
  return (← personal? "shop" cmd init.raw).val

private def updateAll := "ALTER USER ALL IN DATABASE shop SET NAMES"
#guard allRoles updateAll (owner true) == some (.update (.setting none "shop" .clearEncoding))
#guard allRoles updateAll (owner false) == some (.reject "42501")
#guard allRoles updateAll {owner true with objects := []} == none
#guard allRoles updateAll {owner true with actor := "mgr"} ==
  some (.update (.setting none "shop" .clearEncoding))
#guard allRoles "ALTER ROLE ALL IN DATABASE gone SET NAMES" (owner false) == some (.reject "3D000")
#guard allRoles "ALTER ROLE ALL IN DATABASE other SET NAMES" (owner true) == none
#guard allRoles "ALTER ROLE ALL IN DATABASE shop RESET ALL" (owner true) == none
#guard allRoles "ALTER ROLE ALL IN DATABASE shop RESET ALL" (owner false) == some (.reject "42501")
#guard allRoles "ALTER USER ALL SET NAMES" (owner true) == none
#guard implicit "ALTER ROLE CURRENT_USER IN DATABASE shop SET NAMES" == some .clearEncoding
#guard implicit "ALTER USER CURRENT_ROLE IN DATABASE shop SET enable_indexscan TO off" ==
  some (.write "enable_indexscan" "off")
#guard implicit "ALTER USER SESSION_USER IN DATABASE shop SET NAMES" == none
#guard implicit "ALTER ROLE CURRENT_ROLE IN DATABASE other SET NAMES" == none
#guard implicit updateAll == none

example (h : Aligned o s actor) (a : DatabaseActions.Sound o cmd (.reject code)) (out : RoleContract.State) :
    ¬ Transition s actor cmd out := a s actor h out

end SQLean.Tests.DatabaseActions
