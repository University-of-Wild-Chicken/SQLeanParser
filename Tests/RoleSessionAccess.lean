import SQLean.RoleContract.SessionAccess

namespace SQLean.Tests.RoleSessionAccess
open Advanced RoleContract RoleContract.SessionAccess RoleContract.OwnerActions

private def names : SchemaContract.Context :=
  ⟨["admin","peer"],"admin","admin",true,["admin","peer"],[]⟩

private def actor : Session.Facts := ⟨"admin","admin",[("admin",true)],false⟩
private def current : RoleDDL := ⟨.role,.declaration false (.named "peer") []⟩
private def limit : RoleDDL := ⟨.user,.declaration false (.named "peer") [.connectionLimit 7]⟩
private def login : RoleDDL := ⟨.role,.alter (.named "peer") [(.login,false)]⟩
private def create : RoleDDL := ⟨.group,.create "peer" []⟩
private def answer (schema : SchemaContract.Context) (f : Session.Facts)
    (cmd : RoleDDL) (h : roleAction cmd = none) :=
  (check? schema f none cmd h).map Subtype.val

#guard answer names actor current rfl == some (.update .unchanged)
#guard answer names actor limit rfl == some (.update (.limit "peer" 7))
#guard answer names actor login rfl == some (.update (.flags "peer" [(.login,false)]))
#guard answer names actor create rfl == some (.reject "42710")
#guard answer names {actor with readOnly := true} current rfl == none
#guard answer names {actor with superuser := [("admin",false)]} current rfl == none
#guard answer names {actor with superuser := [("admin",true),("peer",false)]} login rfl == none
#guard answer {names with roles := ["admin"]} actor current rfl == none

example (low : SessionAccess.Sound ns (withFlag f n false) db cmd a)
    (high : SessionAccess.Sound ns (withFlag f n true) db cmd a)
    (mem : n ∈ ns.roles) : SessionAccess.Sound ns f db cmd a := combine mem low high

example (h : Aborted settings cmd) : Session.project? settings schema = none := h.no_authorization

end SQLean.Tests.RoleSessionAccess
