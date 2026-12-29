import SQLean.RoleContract.Spec

namespace SQLean.Tests
open Advanced RoleContract

example (s : State) (actor : Entry) (out : State) :
    ¬ Transition s actor ⟨.group,.groupMembers .currentRole true [.named "other",.currentUser]⟩ out :=
  excludes_transition (by decide) s actor out

example (s : State) (actor : Entry) (out : State) :
    ¬ Transition s actor ⟨.role,.declaration false .currentUser [.members .user [.currentRole]]⟩ out :=
  excludes_transition (by decide) s actor out

#guard excludesChange (.declaration true (.named "r") [.validUntil "2025-02-29 00:00:00+00"])
#guard !excludesChange (.declaration false .currentUser [.validUntil "2024-02-29 00:00:00+00"])
#guard !excludesChange (.declaration false .currentUser [.validUntil "tomorrow"])
example : excludesChange (.groupMembers .sessionUser true [.currentUser]) = false := by decide
example : excludesChange (.groupMembers .currentRole false [.currentUser]) = false := by decide
example : excludesChange (.groupMembers (.named "current_role") true [.currentRole]) = false := by decide

end SQLean.Tests
