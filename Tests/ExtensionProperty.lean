import SQLean.InitialCatalog.ExtensionProperty
import SQLean.AdvancedParser

namespace SQLean.Tests.ExtensionProperty
open InitialCatalog.ExtensionProperty

private def result (sql : String) : Option (String × Bool) := do
  let .ok (.routineProperties cmd) := Advanced.parse ("ALTER " ++ sql) | none
  let cert ← check? cmd
  return (cert.issue.getD "00000",cert.unchanged)

#guard stock.length == 8 && stock.all (·.confirmed)
#guard attributes.attributes.all (RoutinePropertyContract.validRow addresses attributes)
#guard result "FUNCTION gen_random_uuid() PARALLEL SAFE" == some ("00000",true)
#guard result "ROUTINE pg_catalog.gen_random_uuid() PARALLEL UNSAFE" == some ("00000",false)
#guard result "FUNCTION gen_random_uuid PARALLEL RESTRICTED" == some ("00000",false)
#guard result "FUNCTION pg_catalog.quote_ident(text) PARALLEL SAFE" == some ("00000",true)
#guard result "FUNCTION quote_ident() PARALLEL SAFE" == some ("42883",false)
#guard result "FUNCTION public.gen_random_uuid() PARALLEL SAFE" == some ("42883",false)
#guard result "FUNCTION missing.gen_random_uuid() PARALLEL SAFE" == some ("3F000",false)
#guard result "FUNCTION missing.gen_random_uuid(no_such_type) PARALLEL SAFE" == some ("42704",false)
#guard result "FUNCTION pg_catalog.abs(text) PARALLEL RESTRICTED" == some ("42883",false)
#guard result "FUNCTION gbtreekey4_in(cstring) PARALLEL SAFE" == some ("42883",false)
#guard result "FUNCTION gbtreekey4_out(gbtreekey4) PARALLEL SAFE" == some ("42704",false)
#guard result "FUNCTION gen_random_uuid(numeric(0)) PARALLEL SAFE" == some ("22023",false)
#guard result "FUNCTION missing.gen_random_uuid(numeric(1,1001)) PARALLEL SAFE" == some ("22023",false)
#guard result "FUNCTION gen_random_uuid(numeric(0) ARRAY) PARALLEL SAFE" == some ("22023",false)
#guard result "FUNCTION gen_random_uuid(varchar(0)) PARALLEL SAFE" == some ("22023",false)
#guard result "FUNCTION gen_random_uuid(bit(0)) PARALLEL SAFE" == some ("22023",false)
#guard result "FUNCTION gen_random_uuid(timestamp(7)) PARALLEL SAFE" == some ("42883",false)
#guard result "FUNCTION gen_random_uuid(numeric(3,-2)) PARALLEL SAFE" == some ("42883",false)
#guard result "FUNCTION pg_catalog.abs(integer) PARALLEL UNSAFE" == none
#guard result "FUNCTION abs PARALLEL SAFE" == none
#guard result "FUNCTION gen_random_uuid() STRICT PARALLEL SAFE" == none
#guard result "PROCEDURE gen_random_uuid() PARALLEL SAFE" == none
#guard result "FUNCTION gen_random_uuid() PARALLEL broken" == none

end SQLean.Tests.ExtensionProperty
