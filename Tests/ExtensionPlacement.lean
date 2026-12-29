import SQLean.ExtensionContract.Placement
namespace SQLean.Tests.ExtensionPlacement
open ExtensionContract ExtensionContract.Placement

private def state : State :=
  {(default : State) with
    actor := "owner", superuser := true, schemas := ["app","other"]
    installed := [⟨"ext","owner","app","1",false,[],none,[]⟩]}

#guard uniform state "absent" "missing" (.refuse "42704")
#guard uniform state "ext" "missing" (.refuse "3F000")
#guard !uniform state "ext" "other" (.refuse "0A000")
#guard !uniform state "ext" "other" (.refuse "55000")
#guard uniform {state with actor := "reader", superuser := false} "ext" "other" (.refuse "42501")
#guard !uniform {state with superuser := false} "ext" "other" (.refuse "42501")

example (r : Checked source cmd) (a b : Bool) (ok : agrees r.state r.ext cmd.destination a b = true)
    (before after : Except String State) :
    run r.state r.ext cmd.destination a b before = run r.state r.ext cmd.destination a b after :=
  (r.sound before ok).trans (r.sound after ok).symm

end SQLean.Tests.ExtensionPlacement
