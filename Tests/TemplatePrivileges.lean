import SQLean.DefaultPrivilegePrerequisites

namespace SQLean.Tests.TemplatePrivileges
open Advanced DefaultPrivilegeContract

private def cmd : DefaultPrivileges :=
  ⟨[],.grant true,.all [],.tables,[.currentRole]⟩
private def dup : DefaultPrivileges :=
  {cmd with scopes := [.roles [.currentRole],.roles [.currentUser]]}
private def col : DefaultPrivileges :=
  {cmd with privileges := .all ["id"]}
private def scopedSchemas : DefaultPrivileges :=
  {cmd with scopes := [.schemas ["app"]], kind := .schemas}

example : ¬ Nonempty (Certificate sc roles templates seqs dup) := by
  rintro ⟨cert⟩
  exact defect_excludes_certificate (issue := .scope) rfl cert

example : ¬ Nonempty (Certificate sc roles templates seqs col) := by
  rintro ⟨cert⟩
  exact defect_excludes_certificate (issue := .privilege) rfl cert

example : ¬ Nonempty (Certificate sc roles templates seqs scopedSchemas) := by
  rintro ⟨cert⟩
  exact defect_excludes_certificate (issue := .namespace) rfl cert

example (s : RoleContract.State) (actor : RoleContract.Entry) (registry : Registry)
    (identity : actor.name = s.schema.currentUser)
    (known : s.schema.roles.contains s.schema.currentUser = true) :
    ∃ after, Valid s actor registry cmd after :=
  selfTemplate_step rfl s actor registry identity known

#guard selfTemplate {cmd with scopes := [.roles [.currentRole,.currentUser]]}
#guard !selfTemplate {cmd with scopes := [.schemas ["s"]]}
#guard !selfTemplate {cmd with grantees := [.sessionUser]}
#guard !selfTemplate {cmd with grantees := [.publicRole]}
#guard !selfTemplate {cmd with grantees := []}
#guard !selfTemplate col
#guard (DefaultPrivilegePrerequisites.inspect? "{\"tables\":[]}" cmd).isSome
#guard (DefaultPrivilegePrerequisites.inspect? "{\"tables\":[],\"roleCatalog\":{}}" cmd).isNone

end SQLean.Tests.TemplatePrivileges
