import SQLean.AdvancedParser
import SQLean.InitialCatalog.ExtensionOperator

namespace Tests.ExtensionOperator
open SQLean SQLean.InitialCatalog.ExtensionOperator

private def key? (sql : String) : Option (Option (Nat × Nat)) := do
  let .ok (.operatorObject cmd) := Advanced.parse sql | none
  return (check? cmd).map (·.args)

#guard key? "ALTER OPERATOR && (_int4,_int4) SET (RESTRICT = eqsel)" == some (some (1007,1007))
#guard key? "ALTER OPERATOR pg_catalog.&& (integer[],pg_catalog._int4) SET (JOIN = NONE)" ==
  some (some (1007,1007))
#guard key? "ALTER OPERATOR % (text,text) SET (RESTRICT = eqsel)" == some (some (25,25))
#guard key? "ALTER OPERATOR public.= (text,text) SET (RESTRICT = eqsel)" == some (some (25,25))
#guard key? "ALTER OPERATOR = (text,text) SET (RESTRICT = eqsel)" == some none
#guard key? "ALTER OPERATOR != (text,text) SET (RESTRICT = eqsel)" == some none
#guard key? "ALTER OPERATOR && (anyarray,anyarray) SET (RESTRICT = eqsel)" == some none
#guard key? "ALTER OPERATOR && (other.ty,other.ty) SET (RESTRICT = eqsel)" == some none
#guard key? "ALTER OPERATOR other.&& (int[],int[]) SET (JOIN = NONE)" == some none
#guard key? "DROP OPERATOR && (int[],int[])" == some none

end Tests.ExtensionOperator
