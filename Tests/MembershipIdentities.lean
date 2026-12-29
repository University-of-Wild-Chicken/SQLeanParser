import SQLean.SessionGucContract.IdentityActions

namespace SQLean.Tests.MembershipIdentities
open SessionGucContract SessionGucContract.Identity Membership

private def user : RoleContract.Entry := ⟨"reader",[.login],false,false,true,none,none⟩
private def graph : RoleContract.MembershipGraph :=
  ⟨[⟨"target","bridge","root",false,false,true⟩,⟨"bridge","reader","root",false,false,true⟩,
    ⟨"inherited","reader","root",true,true,false⟩],[],"root",["root"],false⟩
private def sample : Binding :=
  ⟨["reader","bridge","target","root","inherited","pg_database_owner"],user,graph,some user⟩

example : (Request.named false "target").resolve? sample.facts = some (.selectRole "target") := by decide
example : (Request.named false "inherited").resolve? sample.facts = some (.refuse "42501") := by decide
example : (Request.named true "target").resolve? sample.facts = some (.refuse "42501") := by decide
example : (Request.named true "reader").resolve? sample.facts = some (.authorize "reader") := by decide
example : (Request.named true "reader").resolve? {sample with login := none}.facts = none := by decide
example : (Request.named true "gone").resolve? {sample with login := none}.facts =
    some (.refuse "22023") := by decide
example : (Request.named true "inherited").resolve?
    {sample with login := some {user with name := "root", flags := [.superuser,.login]}}.facts =
    some (.authorize "inherited") := by decide
example : (Request.named false "pg_database_owner").resolve?
    {sample with graph := {graph with databaseOwner := "reader"}}.facts =
    some (.selectRole "pg_database_owner") := by decide

example (p : Projects b s) (r : Checked cmd b.facts) (valid : legal s = true) (usable : ready s = true) :
    Nonempty (Certificate s cmd) ↔ r.action.issue = none := r.iff_success valid usable p.agree

end SQLean.Tests.MembershipIdentities
