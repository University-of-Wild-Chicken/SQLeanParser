import SQLean.AdvancedParser
import SQLean.InitialCatalog.ExtensionOpClass

namespace Tests.ExtensionOpClass
open SQLean SQLean.InitialCatalog.ExtensionOpClass

private def result (s : String) : Option (String × String × Option Nat) := do
  let .ok stmt := Advanced.parse s | none
  let r ← check? stmt
  return (r.code, r.context.stage, r.context.input)

-- Existing stock operators and comparators must be traversed in order.
#guard result "CREATE OPERATOR CLASS renamed FOR TYPE int4 USING gin AS OPERATOR 1 <, FUNCTION 1 btint4cmp(int,int), FUNCTION 2 missing_support(int,internal)" ==
  some ("42883","member",some 23)
#guard result "CREATE OPERATOR CLASS public.renamed FOR TYPE varchar USING gin AS OPERATOR 1 < (text,text), FUNCTION 1 pg_catalog.bttextcmp(text,text), FUNCTION 2 not_installed(text,internal)" ==
  some ("42883","member",some 1043)
#guard result "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 btint4cmp(int4,int8)" ==
  some ("42883","member",some 23)
#guard result "CREATE OPERATOR CLASS t FOR TYPE int[] USING gist AS OPERATOR 3 &&" ==
  some ("42883","member",some 1007)
#guard result "CREATE OPERATOR CLASS t FOR TYPE missing_type USING gist AS OPERATOR 1 <" ==
  some ("42704","input",none)
#guard result "ALTER OPERATOR FAMILY public.array_ops USING gin DROP OPERATOR 1 (int,int)" ==
  some ("42704","family",none)

private def deferred (s : String) : Bool :=
  match Advanced.parse s with
  | .ok stmt => (check? stmt).isNone
  | _ => false

#guard deferred "ALTER OPERATOR FAMILY array_ops USING gin DROP OPERATOR 1 (int,int)"
#guard deferred "CREATE OPERATOR CLASS present FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 btint4cmp(int,int)"
#guard deferred "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, OPERATOR 1 <, FUNCTION 2 not_here(int,internal)"
#guard deferred "CREATE OPERATOR CLASS t FOR TYPE int USING gin FAMILY absent AS OPERATOR 1 %"
#guard deferred "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 < FOR ORDER BY absent"
#guard deferred "CREATE OPERATOR CLASS t FOR TYPE int USING gin AS OPERATOR 1 <, FUNCTION 1 abs(int)"
#guard deferred "CREATE OPERATOR CLASS xyz.t FOR TYPE missing_type USING gin AS OPERATOR 1 <"

end Tests.ExtensionOpClass
