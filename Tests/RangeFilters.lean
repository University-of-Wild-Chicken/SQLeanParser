import SQLean.RoutineContract.RangeFilters

namespace SQLean.Tests.RangeFilters
open SQLean.RoutineContract SQLean.RoutineContract.RangeFilters

private inductive Expected where
  | ok (mode : Action)
  | error (state : String)
  deriving BEq

private def query (arg items condition : String) (volatility := "") : Option Expected := do
  let defn := "CREATE FUNCTION f(a anyelement) RETURNS SETOF anyelement LANGUAGE SQL " ++
    volatility ++ " AS 'SELECT $1'"
  let .ok (.routine r) := Advanced.parse defn | none
  let call ← NamedArguments.read? r ("SELECT " ++ items ++ " FROM public.f(" ++
    arg ++ ") WITH ORDINALITY AS t(a,k) WHERE " ++ condition)
  let d ← NamedArguments.decide? call
  let range ← DeclaredRange.certify? d
  let p ← RangeProjection.project? call.tree (RangeProjection.visible? range.2)
  if let .failed _ code _ := p.result then return .error ("target:" ++ code)
  let f ← check? p
  if let some e := f.issue then return .error e.code
  return .ok (f.action r)

#guard query "1" "*" "NULL" == some (.ok .skip)
#guard query "1" "a AS x" "x" == some (.error "postgresql.42703")
#guard query "1" "a IS TRUE" "x" == some (.error "target:42804")
#guard query "1" "t.*" "t IS NOT DISTINCT FROM NULL" == some (.ok .scan)
#guard query "1" "t.*" "k" == some (.error "postgresql.42804")
#guard query "1" "*" "FALSE AND no_such_field" == some (.error "postgresql.42703")
#guard query "1" "*" "FALSE AND no_such_table.x" == some (.error "postgresql.42P01")
#guard query "false" "t.*" "FALSE AND t.a" == some (.ok .skip)
#guard query "false" "t.*" "t.a AND FALSE" == some (.ok .skip)
#guard query "true" "t.*" "NULL AND a" == some (.ok .skip)
#guard query "true" "t.*" "a AND (NOT NULL) AND a" == some (.ok .skip)
#guard query "true" "t.*" "NOT (a AND NULL)" == some (.ok .conditional)
#guard query "true" "t.*" "t.a OR TRUE" == some (.ok .scan)
#guard query "1" "t.*" "TRUE OR k" == some (.error "postgresql.42804")
#guard query "1" "t.*" "NULL OR FALSE" == some (.ok .skip)
#guard query "NULL::boolean" "t.a" "t.a" == some (.ok .scan)
#guard query "true" "k" "NULL IS UNKNOWN AND NOT FALSE" == some (.ok .scan)
#guard query "true" "k" "NOT (NULL OR TRUE)" "IMMUTABLE" == some (.ok .conditional)
#guard query "true" "k" "t.a AND NOT a" == some (.ok .conditional)
#guard (query "true" "k" "t.unclosed IS NULL").isNone
#guard query "true" "k" "TRUE ORDER BY k" == some (.ok .scan)
#guard query "true" "k" "TRUE ORDER BY k LIMIT 1" == some (.ok .scan)

#guard test (.nullTest false) (.row false false) == some false
#guard test (.nullTest true) (.row false false) == some false
#guard test (.distinct false false) (.row false false) == some true
#guard test (.distinct false false) (.row true false) == some true
#guard test (.nullTest false) (.row true false) == some true

end SQLean.Tests.RangeFilters
