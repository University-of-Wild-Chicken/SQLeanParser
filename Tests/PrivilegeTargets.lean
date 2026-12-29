import SQLean.PrivilegeTarget.Checker
import SQLean.AdvancedParser

namespace SQLean.Tests.PrivilegeTargets
open Advanced

private def empty := "{\"tables\":[]}"
private def known := "{\"tables\":[{\"name\":\"t\",\"columns\":[{\"name\":\"i\",\"type\":\"int\"}]}]}"

private def missing (source sql : String) : Option (List Name) := do
  let .ok (.objectPrivileges c) := parse sql | none
  let miss ← PrivilegeTarget.missing? source c
  return miss.ref.schema.toList ++ [miss.ref.name]

#guard missing empty "GRANT SELECT(i) ON t TO PUBLIC" == some ["t"]
#guard missing empty "REVOKE GRANT OPTION FOR ALL ON t FROM CURRENT_USER CASCADE" == some ["t"]
#guard missing empty "GRANT USAGE ON SEQUENCE app.s TO reader" == some ["app","s"]
#guard missing known "REVOKE ALL ON t,app.u,t FROM PUBLIC" == some ["app","u"]
#guard missing known "GRANT ALL ON t,\"Two Words\",v TO PUBLIC" == some ["Two Words"]
#guard missing empty "GRANT ALL ON pg_class, t TO PUBLIC" == some ["t"]
#guard missing known "GRANT SELECT ON t TO PUBLIC" == none
#guard missing known "GRANT SELECT ON other.t TO PUBLIC" == none
#guard missing empty "GRANT SELECT ON pg_class TO PUBLIC" == none
#guard missing empty "GRANT SELECT ON pg_temp.t TO PUBLIC" == none
#guard missing empty "GRANT SELECT ON db.public.t TO PUBLIC" == none
#guard missing empty "GRANT ALL ON ALL TABLES IN SCHEMA public TO PUBLIC" == none
#guard missing empty "GRANT ALL ON ALL SEQUENCES IN SCHEMA public TO PUBLIC" == none
#guard missing empty "GRANT USAGE ON TYPE t TO PUBLIC" == none
#guard missing "{\"tables\":[],\"privilegeState\":{}}" "GRANT ALL ON t TO PUBLIC" == none
#guard missing "{\"tables\":[],\"rawModeVariables\":[]}" "GRANT ALL ON t TO PUBLIC" == some ["t"]

end SQLean.Tests.PrivilegeTargets
