import SQLean.PrivilegePrerequisites
import SQLean.PrivilegeContract.Checker

namespace SQLean.Tests.PrivilegePrerequisites
open Advanced PrivilegeContract

private def target : Object := ⟨⟨.table,"t",some "app"⟩,"owner",["id"]⟩
private def seq : Object := ⟨⟨.sequence,"s",some "app"⟩,"owner",[]⟩
private def dom : Object := ⟨⟨.domain,"d",some "app"⟩,"owner",[]⟩
private def own : Entry := ⟨target.id,none,"select",some "owner","owner",true⟩
private def col : Entry := {own with column := some "id"}
private def reader : Entry := {own with grantee := some "reader"}
private def state : State :=
  ⟨"db","owner","owner",["owner","reader"],["app"],["app"],["app"],[target,seq,dom],[own,col,reader]⟩
private def cmd : ObjectPrivileges :=
  ⟨.revoke false true,.all [],.objects .table [{name := "t"}],[.currentRole],none⟩
private def missing : ObjectPrivileges :=
  {cmd with targets := .objects .table [{name := "t"},{name := "absent"}]}
private def closed : ClosedNames := [("pg_class","absent")]
private def result (c : ObjectPrivileges) := (check (some state) c 1).toOption.map (·.after.acl)

#guard result cmd == some [reader]
#guard result {cmd with edit := .revoke true false} ==
  some [{own with grantable := false},{col with grantable := false},reader]
#guard (resolve state .table {name := "s"}).isNone
#guard grantTarget state .table {name := "s"} == some seq
#guard grantTarget state .typeName {name := "d"} == some dom
#guard (grantTarget state .sequence {name := "t"}).isNone
#guard firstMissing state closed missing == some "42P01"
#guard (firstMissing state [] missing).isNone
#guard (firstMissing state closed {missing with grantor := some (.named "reader")}).isNone
#guard (firstMissing state [("pg_type","t")] {cmd with targets := .objects .typeName [{name := "t"}]}).isNone
#guard (firstMissing state closed {cmd with targets := .objects .table [{name := "open"},{name := "absent"}]}).isNone
#guard (SQLean.PrivilegePrerequisites.object? "{\"tables\":[]}" cmd).isSome
#guard (SQLean.PrivilegePrerequisites.object? "{\"tables\":[],\"privilegeState\":{}}" cmd).isNone

private def unsupportedRight : ObjectPrivileges :=
  {cmd with privileges := .listed [⟨"create",[]⟩]}

example : ¬ Nonempty (Certificate before unsupportedRight) := by
  rintro ⟨cert⟩
  exact mask_excludes_certificate (issue := "0LP01") rfl cert

#guard (maskError {cmd with privileges := .listed [⟨"usage",[]⟩]}).isNone
#guard (maskError {cmd with privileges := .listed [⟨"rule",[]⟩]}).isNone
#guard (maskError {cmd with targets := .inSchemas false ["app"], privileges := .listed [⟨"trigger",["x"]⟩]}).isNone
#guard maskError {cmd with targets := .objects .sequence [{name := "s"}], privileges := .all ["x"]} == some "0LP01"

example (r : SQLean.PrivilegePrerequisites.Missing source before statement) :
    ¬ Nonempty (Certificate (some before) statement) := r.excludes

example (changes : List Entry) (self : ∀ e ∈ changes, e.grantee = some "owner") :
    reader ∈ changes.foldl (applyOne (.revoke false true)) [own,col,reader] :=
  owner_revoke_preserves "owner" changes reader (by decide) true self _ (by simp)

end SQLean.Tests.PrivilegePrerequisites
