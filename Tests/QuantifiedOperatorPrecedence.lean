import SQLean.AdvancedParser
import SQLean.AdvancedPretty

namespace SQLean.Tests.QuantifiedOperatorPrecedence
open Advanced

private def query : Advanced.Query := {body := .select {items := [.expression 3]}}
private def anyQuery (op : String) (arg : Advanced.Expr) : Advanced.Expr :=
  .pgScalar (.quantifiedOperator ⟨[],op,false⟩ .any true) [arg,.scalarQuery query]
private def onArray (op : String) (q : ArrayQuantifier) (arg : Advanced.Expr) : Advanced.Expr :=
  .pgScalar (.quantifiedOperator ⟨[],op,false⟩ q false) [arg,.array [3]]

private def roundTrip (sql : String) (expected : Advanced.Expr) : Bool :=
  let stmt := Advanced.Statement.query {body := .select {items := [.expression expected]}}
  (Advanced.parse ("SELECT " ++ sql)).toOption == some stmt &&
    (Advanced.parse (renderPostgres stmt)).toOption == some stmt

#guard roundTrip "1 + 2 * ANY (SELECT 3)" (.binary .add 1 (anyQuery "*" 2))
#guard roundTrip "1 + 2 * ANY (ARRAY[3])" (.binary .add 1 (onArray "*" .any 2))
#guard roundTrip "1 - 2 % ALL (ARRAY[3])" (.binary .sub 1 (onArray "%" .all 2))
#guard roundTrip "1 / 2 ^ SOME (ARRAY[3])" (.binary .div 1 (onArray "^" .some 2))
#guard roundTrip "1 ~ 2 + ANY (SELECT 3)" (.regex 1 (anyQuery "+" 2) false false)
#guard roundTrip "~ 2 * ANY (SELECT 3)" (.pgScalar .complement [anyQuery "*" 2])

-- Equal and weaker operators associate to the left. Explicit OPERATOR
-- syntax gives even a multiplication symbol the general operator level.
#guard roundTrip "1 * 2 / ANY (SELECT 3)" (anyQuery "/" (.binary .mul 1 2))
#guard roundTrip "1 * 2 + ALL (ARRAY[3])" (onArray "+" .all (.binary .mul 1 2))
#guard roundTrip "1 + 2 OPERATOR(pg_catalog.*) ANY (ARRAY[3])"
  (.pgScalar (.quantifiedOperator ⟨["pg_catalog"],"*",true⟩ .any false)
    [.binary .add 1 2,.array [3]])
#guard roundTrip "1 + 2 = ANY (SELECT 3)" (.quantifiedQuery .eq .any (.binary .add 1 2) query)
#guard roundTrip "1 + 2 = ANY (ARRAY[3])" (.quantifiedComparison .eq .any (.binary .add 1 2) (.array [3]))
#guard (Advanced.parse "SELECT 1 + 2 * ANY ()").isOk == false
#guard (Advanced.parseSQLite "SELECT 1 + 2 * ANY (SELECT 3)").isOk == false

end SQLean.Tests.QuantifiedOperatorPrecedence
