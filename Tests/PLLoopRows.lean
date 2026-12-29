import SQLean.PLLoopRows.Checker
import SQLean.AdvancedParser
import SQLean.SchemaJson

namespace SQLean.Tests.PLLoopRows
open Advanced SQLean.PLLoopRows

private def tables := "{\"tables\":[{\"name\":\"d\",\"primaryKey\":[\"id\"],\"columns\":[{\"name\":\"id\",\"type\":\"int\"},{\"name\":\"v\",\"type\":\"item\"},{\"name\":\"w\",\"type\":\"item[]\"}]}]}"
private def types := "{\"tables\":[{\"schema\":\"public\",\"name\":\"item\",\"exposeUnqualified\":true,\"columns\":[{\"name\":\"n\",\"type\":\"integer\"}]}]}"
private def empty := "{\"tables\":[]}"

private def probe (sql : String) (catalog := tables) (descriptors := types) (fuel := 1024) : Option String := do
  let .ok stmt := parse sql | none
  let ts ← (decodeCatalogJson catalog).toOption
  let rows ← (decodeCatalogJson descriptors).toOption
  let outcome ← check? .basicV37 ts rows stmt fuel
  return (outcome.issue.map (·.code)).getD "accepted"

private def change := "UPDATE d SET (v.n,w[1].n)=(SELECT 4,5)"
private def out := " RETURNING (v).n AS x,(w[1]).n AS y"
private def update := change ++ out
private def upsert := "INSERT INTO d(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET v.n=4,w[1].n=5" ++ out
private def project (write fields : String) := "WITH c(a,b) AS (" ++ write ++ ") SELECT " ++ fields ++ " FROM c"
private def routine (query : String) (action := "i:=rowvar.x; j:=rowvar.y;") :=
  "CREATE FUNCTION f() RETURNS TABLE (i int,j int) LANGUAGE plpgsql AS $$ DECLARE rowvar record; " ++
  "BEGIN FOR rowvar IN " ++ query ++ " LOOP " ++ action ++ " RETURN NEXT; END LOOP; END $$"

#guard probe (routine update) == some "accepted"
#guard probe (routine upsert) == some "accepted"
#guard probe (routine (project upsert "a AS x,b AS y")) == some "accepted"
#guard probe (routine (project update "b AS x,a AS y")) == some "accepted"
#guard probe (routine (project update "b AS x,b AS y")) == some "accepted"
#guard probe (routine (project update "b") "j:=rowvar.b; i:=rowvar.b;") == some "accepted"
#guard probe (routine update "j:=rowvar.y; i:=rowvar.x;") == some "accepted"
#guard probe (routine change) == some "plpgsql_loop.no_result"
#guard probe (routine update) empty empty == some "postgresql.42P01"
#guard probe (routine (project upsert "a AS x,b AS y")) empty empty == some "postgresql.42P01"
#guard probe (routine (project update "a,b")) == some "postgresql.42703"
#guard probe (routine upsert "i:=rowvar.y; j:=rowvar.z;") == some "postgresql.42703"
#guard (probe (routine (project update "a AS x,b AS x"))).isNone
#guard (probe (routine (project update "a AS x,b+1 AS y"))).isNone
#guard (probe (routine update "i:=rowvar.x;")).isNone
#guard (probe (routine update "i:=rowvar.x; i:=rowvar.y;")).isNone
#guard (probe (routine update "i:=other.x; j:=other.y;")).isNone
#guard (probe (routine update) tables empty).isNone
#guard (probe (routine update) tables types 0).isNone
#guard (probe ((routine upsert).replace "i int" "i text")).isNone

private def nested := "{\"tables\":[{\"schema\":\"public\",\"name\":\"item\",\"exposeUnqualified\":true,\"columns\":[{\"name\":\"n\",\"type\":\"integer[]\"}]}]}"
private def readArray := "UPDATE d SET v.n[1]=4 RETURNING (v).n[1]"

#guard probe (routine readArray "i:=rowvar.n; j:=rowvar.n;") tables nested == some "accepted"
#guard probe (routine readArray "i:=rowvar.v; j:=rowvar.n;") tables nested == some "postgresql.42703"
#guard probe (routine (readArray ++ " AS v") "i:=rowvar.v; j:=rowvar.v;") tables nested == some "accepted"

end SQLean.Tests.PLLoopRows
