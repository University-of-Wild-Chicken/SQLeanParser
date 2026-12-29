import SQLean.SessionGucContract.IdentityActions

namespace SQLean.Tests.IdentityActions
open Advanced SessionGucContract SessionGucContract.Identity

example : read? (.special .localScope (.authorization none)) =
    some ⟨.restore true,.localScope,false⟩ := by decide
example : read? (.reset "ROLE") = some ⟨.restore false,.implicit,true⟩ := by decide +kernel
example : read? (.special .implicit (.role "none")) = some ⟨.clear,.implicit,false⟩ := by decide
example : (Request.named false "app").resolve? unknown = none := rfl

private def login : SchemaContract.Context :=
  ⟨["login","app","other"],"login","login",false,["login","app"],[]⟩

example : (Request.named false "app").resolve? (fromSchema login) = some (.selectRole "app") := by decide
example : (Request.named false "other").resolve? (fromSchema login) = some (.refuse "42501") := by decide
example : (Request.named false "other").resolve? (fromSchema {login with currentUser := "app"}) = none :=
  switched _ (by decide) (by decide) (by decide)
example : (Request.named true "app").resolve? (fromSchema login) = none := login_unknown _ (by decide)
example : (Request.named true "missing").resolve? (fromSchema login) = some (.refuse "22023") :=
  missing _ (by decide)

example (e : Entry) (h : e.name = "role") : (Action.restore true).value e = e.reset := by
  simp [Action.value,h]
example (e : Entry) (h : e.name = "role") :
    (Action.authorize "app").value e = ⟨"none",true⟩ := by simp [Action.value,h]

example (r : Checked cmd f) (valid : legal s = true) (usable : ready s = true) (agree : f.Agree s) :
    Nonempty (Certificate s cmd) ↔ r.action.issue = none := r.iff_success valid usable agree
end SQLean.Tests.IdentityActions

