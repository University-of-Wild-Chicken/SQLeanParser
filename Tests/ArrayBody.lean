import SQLean.InitialCatalog.ArrayBody

namespace SQLean.Tests.ArrayBody

private def header := "CREATE FUNCTION public.walk_values(anyarray, OUT item anyelement, OUT ordinal int) " ++
  "RETURNS SETOF record LANGUAGE SQL AS 'SELECT "

private def statement (expr : String) : String :=
  header ++ expr ++ " FROM pg_catalog.generate_series(1,2,1) AS walk(i)';"

private def accepts (sql : String) : Bool :=
  match Advanced.parse sql with
  | .ok stmt => (InitialCatalog.ArrayBody.certify? sql stmt).isSome
  | _ => false

#guard accepts (statement "$1[i], i")
#guard accepts (statement "$1[i], i OPERATOR(pg_catalog.+) 2")
#guard accepts ((statement "$1[i], 2").replace "walk_values" "_pg_expandarray")
#guard !accepts (statement "$1[missing], i")
#guard !accepts (statement "$1[i], $2")
#guard !accepts (statement "$1[i], true")
-- The first projection is legal with integer[] and fails with boolean[].
#guard !accepts (statement "i, i")
#guard !accepts ((statement "$1[i], i").replace "1,2,1" "1,2,false")
#guard !accepts ((statement "$1[i], i").replace "public." "missing.")
#guard !accepts ((statement "$1[i], i").replace "pg_catalog." "app.")
#guard !accepts ((statement "$1[i], i").replace "OUT ordinal int" "OUT ordinal text")

private def mixedSources : Bool := Id.run do
  let .ok stmt := Advanced.parse (statement "$1[i], i") | return false
  return (InitialCatalog.ArrayBody.body? (statement "$1[i], 2") stmt).isNone

#guard mixedSources

end SQLean.Tests.ArrayBody
