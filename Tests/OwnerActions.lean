import SQLean.AdvancedParser
import SQLean.RoleContract.OwnerActions

namespace SQLean.Tests.OwnerActions
open Advanced RoleContract RoleContract.OwnerActions

private def role (n : Name) (super := false) : ObjectOwnerContract.Role :=
  ⟨n,super,true,true,true,[],[]⟩

private def base : Owners.Inventory :=
  {database := "shop", actor := "maker", sessionUser := "maker"
   roles := [role "maker" true,role "buyer",role "seller"]
   searchPath := [], usableSchemas := [], objects := []
   closedNames? := some [("pg_database","missing"),("pg_authid","fresh")]}

private def run (sql : String) (data := base) : Option Answer := do
  let .roleDDL cmd ← (Advanced.parse sql).toOption | none
  let source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("objectOwners",Lean.toJson data)]).compress
  return (← OwnerActions.check? source cmd).result.val

private def buyer := {base with actor := "buyer"}

#guard run "ALTER ROLE ALL SET NAMES" == some (.update (.setting none none .clearEncoding))
#guard run "ALTER USER CURRENT_ROLE RESET ALL" == some (.update (.setting (some "maker") none .clearAll))
#guard run "ALTER ROLE client RESET ALL" == none
#guard run "ALTER USER buyer IN DATABASE shop SET enable_seqscan TO OFF" ==
  some (.update (.setting (some "buyer") (some "shop") (.write "enable_seqscan" (some "off"))))
#guard run "ALTER ROLE buyer SET enable_seqscan TO 'maybe'" == some (.reject "22023")
#guard run "ALTER ROLE client SET enable_seqscan TO 'maybe'" == none
#guard run "ALTER ROLE buyer IN DATABASE missing SET enable_seqscan TO 'maybe'" == some (.reject "3D000")
#guard run "ALTER USER SESSION_USER RESET application_name" ==
  some (.update (.setting (some "maker") none (.write "application_name" none)))
#guard run "ALTER ROLE ALL IN DATABASE missing SET NAMES" == some (.reject "3D000")
#guard run "ALTER ROLE ALL IN DATABASE fresh SET NAMES" == none
#guard run "ALTER ROLE ALL IN DATABASE shop SET NAMES"
  {base with closedNames? := some [("pg_database","shop")]} == none
#guard run "ALTER ROLE ALL SET enable_hashjoin FROM CURRENT" == none
#guard run "ALTER ROLE CURRENT_ROLE SET NAMES" buyer ==
  some (.update (.setting (some "buyer") none .clearEncoding))
#guard run "ALTER ROLE SESSION_USER SET NAMES" buyer == none
#guard run "ALTER ROLE CURRENT_ROLE RESET ALL" buyer == none
#guard run "ALTER ROLE ALL SET NAMES" buyer == some (.reject "42501")
#guard run "ALTER ROLE ALL IN DATABASE shop SET NAMES" buyer == none
#guard run "ALTER USER CURRENT_ROLE INHERIT" == some (.update (.flags "maker" [(.inheritRole,true)]))
#guard run "ALTER ROLE CURRENT_ROLE CONNECTION LIMIT -1" == some (.update (.limit "maker" (-1)))
#guard run "ALTER ROLE CURRENT_ROLE CONNECTION LIMIT -2" == none
#guard run "ALTER ROLE buyer PASSWORD NULL" == some (.update (.clearPassword "buyer"))
#guard run "ALTER ROLE buyer NOLOGIN" buyer == some (.reject "42501")
#guard run "ALTER ROLE seller NOLOGIN" buyer == none
#guard run "CREATE GROUP fresh" == some (.update (.create .group "fresh"))
#guard run "CREATE USER buyer" == some (.reject "42710")
#guard run "CREATE GROUP unknown" == none
#guard run "DROP ROLE fresh" == some (.reject "42704")
#guard run "DROP ROLE IF EXISTS fresh" == some (.update .unchanged)
#guard run "DROP USER maker" == some (.reject "55006")
#guard run "DROP USER buyer" == none
#guard run "ALTER GROUP SESSION_USER ADD USER CURRENT_ROLE" == some (.reject "0LP01")
#guard run "ALTER GROUP buyer DROP USER buyer" == some (.update .unchanged)
#guard run "ALTER GROUP buyer ADD USER seller" == none

example (a : Checked o cmd) (h : Completion o s actor) (ok : a.val = .update effect) :
    Transition s actor cmd (effect.apply s) := by
  have exactStep := a.property s actor h
  rw [ok] at exactStep
  exact exactStep

example (a : Checked o cmd) (h : Completion o s actor) (bad : a.val = .reject state) :
    ¬ Transition s actor cmd out := by
  have rejected := a.property s actor h
  rw [bad] at rejected
  exact rejected out

end SQLean.Tests.OwnerActions
