import SQLean.CatalogObjectContract.Dependencies

namespace SQLean.Tests.ObjectDependencies
open CatalogObjectContract CatalogObjectContract.Dependencies

private def address : Address := ⟨"pg_proc",42000,0⟩
private def other : Membership := ⟨⟨"pg_type",42001,0⟩,none,[],[]⟩
private def row (acl : List String) : Membership := ⟨address,none,[(0,acl)],[]⟩
private def input (m : Membership) : State := {(default : State) with membership := [m,other]}

#guard (row ["owner=X/owner"]).link == (row ["=X/owner"]).link
#guard memberLink (input other) address == none
#guard (membershipPermission (input other) address 22000 true none).isOk == false
#guard !(membershipPermission (input other) address 22000 true (some other.link)).isOk
#guard (membershipPermission (input other) address 22000 true (some (row []).link)).isOk
#guard match membershipPermission (input other) address 22000 false (some (row []).link) with
  | .error (.sql "55000") => true | _ => false

private def enrolled := membershipPatch (input (row ["=X/owner"])) address 22000 true
#guard enrolled.membership ==
  [⟨address,some 22000,[(0,["=X/owner"])],[(0,["=X/owner"])]⟩,other]
#guard (membershipPatch {input other with membership := enrolled.membership} address 22000 false).membership ==
  [row ["=X/owner"],other]

example (c : Checked src cmd) (same : Agrees c.input before (target cmd))
    (ok : c.decision = .member a e add) (wf : legal before = true) :
    ∃ cert : Certificate (some before) cmd, cert.address = a ∧ cert.after = membershipPatch before a e add := by
  have checked := c.sound
  rw [ok] at checked
  exact checked before same wf

example (c : Checked src cmd) (same : Agrees c.input before (target cmd))
    (bad : c.decision = .refused code) : ¬ Nonempty (Certificate (some before) cmd) :=
  c.excludes same bad

end SQLean.Tests.ObjectDependencies
