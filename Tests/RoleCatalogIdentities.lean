import SQLean.RoleContract.CatalogIdentities

namespace SQLean.Tests.RoleCatalogIdentities
open Advanced RoleContract RoleContract.CatalogIdentities

private def observation (superuser : Bool) : String :=
  let roles : ForeignContract.State := ⟨"alice","bob",["alice","bob","carol"],superuser,[],[],[]⟩
  (Lean.Json.mkObj [("tables",.arr #[]),("foreignState",Lean.toJson roles)]).compress

private def result (high : Bool) (cmd : RoleDDL) :=
  (CatalogIdentities.check? (observation high) cmd).map (·.result.val)
private def lookup (target : SchemaRole) : RoleDDL := ⟨.role,.declaration false target []⟩

#guard result false (lookup .currentRole) == some (.update .unchanged)
#guard result false (lookup (.named "alice")) == some (.update .unchanged)
#guard result false (lookup (.named "carol")) == none
#guard result true (lookup (.named "carol")) == some (.update .unchanged)
#guard result false (lookup .sessionUser) == none
#guard result true (lookup .sessionUser) == some (.update .unchanged)
#guard result true (lookup (.named "absent")) == some (.reject "42704")
#guard result false (lookup (.named "absent")) == some (.reject "42704")
#guard result false (lookup (.named "pg_absent")) == some (.reject "42939")
#guard result true ⟨.group,.create "carol" []⟩ == some (.reject "42710")
#guard result true ⟨.group,.create "newrole" []⟩ == some (.update (.create .group "newrole"))
#guard result false ⟨.group,.create "newrole" []⟩ == none
#guard result true ⟨.user,.drop "absent" true⟩ == some (.update .unchanged)
#guard result false ⟨.user,.drop "absent" true⟩ == none
#guard result true ⟨.role,.drop "carol" false⟩ == none
#guard result true ⟨.role,.declaration false .currentRole [.password .plain none]⟩ == none

#guard result false ⟨.role,.membership ⟨"alice",.named "missing",none,.grant []⟩⟩ ==
  some (.reject "42704")
#guard result true ⟨.role,.membership ⟨"alice",.named "bob",some (.named "missing"),.grant []⟩⟩ ==
  some (.reject "42704")
#guard result true ⟨.role,.membershipList ⟨[⟨"bob",[]⟩,⟨"alice",[]⟩],[.named "absent"],none,.grant []⟩⟩ ==
  some (.reject "42704")
#guard result false ⟨.role,.membership ⟨"bob",.named "carol",none,.grant []⟩⟩ == none

example (c : CatalogIdentities.Certificate src cmd) :
    SessionAccess.Sound c.input.names c.input.facts none cmd c.result.val := c.result.property

end SQLean.Tests.RoleCatalogIdentities
