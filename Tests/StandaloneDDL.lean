import SQLean.AdvancedParser
import SQLean.InitialCatalog.StandaloneDDL
import SQLean.InitialCatalog.StandaloneCallable

namespace SQLean.Tests.StandaloneDDL
open InitialCatalog

private def callable (sql : String) (reason := "callable_definition.coverage") : String := Id.run do
  let .ok (.callableDefinition cmd) := Advanced.parse sql | return "parse"
  let some c := StandaloneCallable.check? reason cmd | return "outside"
  match c.row with
  | .distance op => return if op.left == 1082 && op.right == 1082 && op.result == 23 &&
      op.commutator == op.oid then "date" else "wrong"
  | .sorted _ agg sort => return if agg.trans == 459 && agg.stateType == 25 && sort == 664 then "text" else "wrong"

private def distance := "CREATE OPERATOR <-> (LEFTARG=date, RIGHTARG=date, PROCEDURE=date_mi, COMMUTATOR='<->')"
private def minimum := "CREATE AGGREGATE min(text) (SFUNC=text_smaller, STYPE=text, SORTOP = "
#guard callable distance == "date"
#guard callable (distance.replace "RIGHTARG=date" "RIGHTARG=int") == "outside"
#guard callable distance "operator_object.catalog" == "outside"
#guard callable (minimum ++ "<, PARALLEL=SAFE, COMBINEFUNC=text_smaller)") == "text"
#guard callable (minimum ++ ">)") == "outside"
#guard callable (minimum ++ "OPERATOR(public.<))") == "outside"

private def ddl (sql : String) (reason := "role.catalog") (schema := "{\"tables\":[]}") : String := Id.run do
  let .ok stmt := Advanced.parse sql | return "parse"
  let some c := InitialCatalog.StandaloneDDL.check? schema reason stmt | return "outside"
  match c.result.outcome with
  | .failure code => return code
  | .effect key => return key

private def setting := " IN DATABASE otherdb SET enable_seqscan TO 'on'"
private def login := "ALTER ROLE CURRENT_ROLE LOGIN PASSWORD 'sample'"
#guard ddl ("ALTER ROLE CURRENT_USER" ++ setting) == "3D000"
#guard ddl ("ALTER ROLE missing" ++ setting) == "42704"
#guard ddl "CREATE SEQUENCE IF NOT EXISTS absent.s AS text" "sequence.catalog" == "3F000"
#guard ddl login == "outputRoleRegistration"
#guard ddl login "sequence.catalog" == "outside"
#guard ddl login "role.catalog" "{\"tables\":[],\"roleCatalog\":{}}" == "outside"
#guard ddl "ALTER ROLE CURRENT_ROLE LOGIN NOLOGIN PASSWORD 'sample'" == "outside"
#guard ddl "ALTER ROLE CURRENT_ROLE PASSWORD 'md5sample'" == "outside"
#guard ddl "CREATE ROLE ordinary PASSWORD 'sample'" == "outputRoleRegistration"
#guard ddl "CREATE ROLE ordinary LOGIN PASSWORD 'sample'" == "outside"

private def noChange (sql : String) : Option Bool := do
  let .ok (.roleDDL cmd) := Advanced.parse sql | none
  return (← RoleRegistration.check cmd).unchanged

#guard noChange "ALTER ROLE CURRENT_ROLE PASSWORD ''" == some true
#guard noChange "ALTER USER CURRENT_USER LOGIN PASSWORD ''" == some true
#guard noChange login == some false

end SQLean.Tests.StandaloneDDL
