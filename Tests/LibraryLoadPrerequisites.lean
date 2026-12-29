import SQLean.LibraryLoadContract.Prerequisites

namespace SQLean.Tests.LibraryLoadPrerequisites
open LibraryLoadContract Prerequisites

private def base : State :=
  ⟨true,[⟨"module.so",["first","alias"],true⟩],["absent"],[]⟩

private def run (s : State) (name : String) : String := Id.run do
  match check (some s) name 1024 with
  | .ok cert => return toString cert.after.loaded.length
  | .error (.invalid d) | .error (.unsupported d) => return d.code
  | _ => return "fuel"

#guard run base "first" == "1"
#guard run {base with loaded := ["module.so"]} "alias" == "1"
#guard run base "unresolved" == "load.resolution"
#guard run base "absent" == "postgresql.58P01"
#guard run {base with superuser := false} "absent" == "postgresql.42501"
#guard run {base with libraries := [⟨"module.so",["first"],false⟩]} "first" == "load.initialization"
#guard run {base with absent := ["alias"]} "first" == "load.session"
#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"libraryLoadState\":{}}"

end SQLean.Tests.LibraryLoadPrerequisites
