import SQLean.InitialCatalog.Callable
import SQLean.AdvancedParser

namespace SQLean.Tests.ExtensionCallable
open InitialCatalog.Callable

private def issue (sql : String) : Option String := do
  let .ok (.callableDefinition cmd) := Advanced.parse ("CREATE " ++ sql) | none
  let .error (.sql code) := evaluate cmd | none
  return code

#guard issue "OPERATOR <-> (LEFTARG = date, RIGHTARG = date, PROCEDURE = no_dist, COMMUTATOR = '<->')" == some "42883"
#guard issue "OPERATOR && (LEFTARG = _int4, RIGHTARG = _int4, PROCEDURE = missing_proc, COMMUTATOR = '&&', JOIN = eqjoinsel)" == some "42883"
#guard issue "OPERATOR <-> (LEFTARG = time, RIGHTARG = absent_type, PROCEDURE = no_dist)" == some "42704"
#guard issue "AGGREGATE firstval(missing_arg) (SFUNC = foldval, STYPE = int4, SORTOP = <, PARALLEL = SAFE)" == some "42704"
#guard issue "AGGREGATE firstval(int4) (SFUNC = foldval, STYPE = int4, SORTOP = <, PARALLEL = SAFE)" == none
#guard issue "AGGREGATE firstval(missing_arg) (SFUNC = foldval, STYPE = int4, SORTOP = <, PARALLEL = bad)" == none

end SQLean.Tests.ExtensionCallable
