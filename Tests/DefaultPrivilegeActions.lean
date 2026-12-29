import SQLean.DefaultPrivilegeContract.Actions

namespace SQLean.Tests.DefaultPrivilegeActions
open Advanced DefaultPrivilegeContract DefaultPrivilegeContract.Actions

private def ctx : SchemaContract.Context := ⟨["login","owner","reader"],"login","owner",false,[],
  [⟨"private","reader"⟩]⟩
private def own : DefaultPrivileges :=
  ⟨[],.grant true,.all [],.sequences,[.currentRole]⟩
private def named : DefaultPrivileges :=
  ⟨[.schemas ["private","private"]],.grant false,.all [],.routines,[.publicRole,.sessionUser,.named "reader"]⟩
private def empty : Registry := ⟨"postgres",[],["owner","reader"]⟩
private def selected (cmd : DefaultPrivileges) := do
  let prior ← DefaultPrivilegePrerequisites.inspect? "{\"tables\":[]}" cmd
  return (← global? prior).effect
private def decide (cmd : DefaultPrivileges) := do
  let r ← named? ctx cmd
  match r with
  | .change _ => return "00000"
  | .reject state _ => return state

#guard selected own == some (action own ["usage","select","update"])
#guard selected named == none
#guard selected {own with grantees := [.named "owner"]} == none
#guard selected {own with scopes := [.roles [.sessionUser]]} == none
#guard decide named == some "00000"
#guard decide {named with scopes := [.roles [.named "owner"]]} == some "00000"
#guard decide {named with scopes := [.roles [.sessionUser]]} == none
#guard decide {named with scopes := [.schemas ["absent"]]} == some "3F000"
#guard decide {named with grantees := [.named "missing"], scopes := [.schemas ["absent"]]} == some "42704"
#guard decide {named with edit := .grant true} == some "0LP01"
#guard decide {named with kind := .schemas} == some "0LP01"
#guard decide {named with privileges := .all ["not_a_column"]} == none
#guard ((action named ["execute"]).apply ctx empty).map (·.rows.length) == some 1
#guard ((action named ["execute"]).apply ctx empty).map free == some []

private def restore := {own with edit := PrivilegeEdit.revoke true false}
#guard ((action own (rights .sequences)).apply ctx empty).bind
  ((action restore (rights .sequences)).apply ctx) == some empty

example (c : Success context cmd) (h : Matches context s actor) :
    ∃ out, c.effect.apply s.schema r = some out ∧
      ∀ other, Valid s actor r cmd other ↔ other = out := c.unique h r

end SQLean.Tests.DefaultPrivilegeActions
