import SQLean.PLQualifiedRows.Checker
import SQLean.AdvancedParser
import SQLean.SchemaJson

namespace SQLean.Tests.PLQualifiedRows
open Advanced SQLean.PLQualifiedRows

private def tables := "{\"tables\":[{\"name\":\"d\",\"primaryKey\":[\"id\"],\"columns\":[{\"name\":\"id\",\"type\":\"int\"},{\"name\":\"v\",\"type\":\"item\"},{\"name\":\"w\",\"type\":\"item[]\"}]}]}"
private def types := "{\"tables\":[{\"schema\":\"public\",\"name\":\"item\",\"exposeUnqualified\":true,\"columns\":[{\"name\":\"n\",\"type\":\"integer\"}]}]}"
private def empty := "{\"tables\":[]}"

private def probe (b : String) (catalog := tables) (descriptors := types) (fuel := 1024) : Option String := do
  let text := "CREATE FUNCTION f() RETURNS TABLE (i int,j int) LANGUAGE plpgsql AS $$ <<top>> DECLARE " ++ b ++ " END top $$"
  let .ok stmt := parse text | none
  let ts ← (decodeCatalogJson catalog).toOption
  let rows ← (decodeCatalogJson descriptors).toOption
  let outcome ← check? .basicV37 ts rows stmt fuel
  return (outcome.issue.map (·.code)).getD "accepted"

private def change := "UPDATE d SET (v.n,w[1].n)=(SELECT 4,5)"
private def out := " RETURNING (v).n AS x,(w[1]).n AS y"
private def write := change ++ out
private def insert := "INSERT INTO d(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET v.n=4,w[1].n=5" ++ out
private def read := "SELECT 4 AS x,5 AS y"
private def emit := " LOOP i:=r.x; j:=r.y; RETURN NEXT; END LOOP;"
private def cursor (q : String) (name := "top.cur") :=
  "cur CURSOR FOR " ++ q ++ "; BEGIN FOR r IN " ++ name ++ emit
private def fields (q : String) (targets := "top.r.x,top.r.y") :=
  "r record; BEGIN SELECT 0 AS x,0 AS y INTO r; FOR " ++ targets ++ " IN " ++ q ++ emit
private def bound := "cur NO SCROLL CURSOR FOR " ++ write ++ "; BEGIN OPEN top.cur;"
private def opened := "cur refcursor; BEGIN OPEN top.cur FOR " ++ insert ++ ";"
private def finish := " FETCH cur INTO j,i; CLOSE top.cur; RETURN NEXT;"
private def formal := "cur CURSOR (x int) FOR SELECT x AS x,x+1 AS y; BEGIN FOR r IN top.cur"
private def shadow := "cur CURSOR FOR " ++ read ++ "; BEGIN DECLARE cur CURSOR FOR SELECT 6 AS x,7 AS y; BEGIN FOR r IN "

#guard probe (cursor read) == some "accepted"
#guard probe (cursor write) == some "accepted"
#guard probe (cursor insert "cur") == some "accepted"
#guard probe (fields insert) == some "accepted"
#guard probe (fields write "top.r.y,r.x") == some "accepted"
#guard probe (fields "SELECT 1,2") == some "accepted"
#guard probe (bound ++ finish) == some "accepted"
#guard probe (opened ++ finish) == some "accepted"
#guard probe (formal ++ "(2)" ++ emit) == some "accepted"
#guard probe (formal ++ "(x:=2)" ++ emit) == some "accepted"
#guard probe (shadow ++ "cur" ++ emit ++ " END;") == some "accepted"
#guard probe (shadow ++ "top.cur" ++ emit ++ " END;") == some "accepted"
#guard probe (cursor write) empty empty == some "postgresql.42P01"
#guard probe (fields insert) empty empty == some "postgresql.42P01"
#guard probe (cursor change) == some "plpgsql_loop.no_result"
#guard probe (fields change) == some "plpgsql_loop.no_result"
#guard probe ((cursor write).replace "r.y" "r.z") == some "postgresql.42703"
#guard probe (fields write "top.r.z,r.y") == some "postgresql.42703"
#guard probe ((fields read).replace "j:=r.y" "j:=r.z") == some "postgresql.42703"
#guard (probe (fields read "top.r.x,r.x")).isNone
#guard (probe (fields read "other.r.x,r.y")).isNone
#guard (probe (cursor read "wrong.cur")).isNone
#guard (probe (bound ++ finish.replace "CLOSE top.cur" "CLOSE wrong.cur")).isNone
#guard (probe (bound ++ finish.replace "CLOSE top.cur;" "")).isNone
#guard (probe (opened ++ finish.replace "j,i" "i,i")).isNone
#guard (probe (formal ++ "(y:=2)" ++ emit)).isNone
#guard (probe (formal ++ "(x=>2)" ++ emit)).isNone
#guard (probe (formal ++ "(1,2)" ++ emit)).isNone
#guard (probe (cursor write) tables empty).isNone
#guard (probe (fields read) tables types 0).isNone

end SQLean.Tests.PLQualifiedRows
