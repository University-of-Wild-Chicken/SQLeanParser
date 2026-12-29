import SQLean.PLMutationRows.Checker
import SQLean.AdvancedParser
import SQLean.SchemaJson

namespace SQLean.Tests.PLMutationRows
open Advanced SQLean.PLMutationRows

private def catalog := "{\"tables\":[{\"name\":\"d\",\"schema\":\"public\",\"exposeUnqualified\":true,\"primaryKey\":[\"k\"],\"columns\":[{\"name\":\"k\",\"type\":\"integer\"},{\"name\":\"c\",\"type\":\"pair\"},{\"name\":\"a\",\"type\":\"pair[]\"}]},{\"name\":\"sink\",\"columns\":[{\"name\":\"u\",\"type\":\"integer\"},{\"name\":\"v\",\"type\":\"integer\"}]}]}"
private def records := "{\"tables\":[{\"name\":\"pair\",\"schema\":\"public\",\"exposeUnqualified\":true,\"columns\":[{\"name\":\"x\",\"type\":\"integer\"}]}]}"
private def empty := "{\"tables\":[]}"

private def decision (sql : String) (tables := catalog) (composites := records)
    (fuel := 1024) : Option String := do
  let .ok stmt := parse sql | none
  let ts ← (decodeCatalogJson tables).toOption
  let rows ← (decodeCatalogJson composites).toOption
  let outcome ← check? .basicV37 ts rows stmt fuel
  return (outcome.issue.map (·.code)).getD "accepted"

private def grouped :=
  "UPDATE d SET (c.x,a[1].x)=(SELECT 3,4) RETURNING (c).x,(a[1]).x"
private def conflict :=
  "INSERT INTO d(k) VALUES (9) ON CONFLICT(k) DO UPDATE SET (c.x,a[1].x)=ROW(3,4) RETURNING (c).x,(a[1]).x"
private def projected (write : String) (cols := "i,j") :=
  "WITH w(i,j) AS (" ++ write ++ ") SELECT " ++ cols ++ " FROM w"
private def function (body : String) (fields := "p int,q int") :=
  "CREATE FUNCTION f() RETURNS TABLE (" ++ fields ++ ") LANGUAGE plpgsql AS $$ BEGIN " ++ body ++ "; END $$"
private def streamed (write : String) (fields := "p int,q int") :=
  function ("RETURN QUERY " ++ write) fields
private def stored (write : String) :=
  "DO $$ DECLARE p int; q int; BEGIN " ++ write ++
  " INTO STRICT p,q; INSERT INTO sink VALUES(p,q); END $$"

#guard decision (streamed grouped) == some "accepted"
#guard decision (streamed (projected conflict)) == some "accepted"
#guard decision (function (conflict ++ " INTO STRICT p,q; RETURN NEXT")) == some "accepted"
#guard decision (stored (projected grouped)) == some "accepted"
#guard decision (stored conflict) == some "accepted"
#guard decision (streamed (projected grouped)) empty empty == some "postgresql.42P01"
#guard decision (streamed conflict "p text,q int") == some "postgresql.42804"
#guard decision (streamed grouped "p int") == some "postgresql.42804"
#guard (decision (streamed grouped) catalog empty).isNone
#guard (decision (streamed grouped) catalog records 0).isNone
#guard (decision (streamed (projected grouped "j,i"))).isNone
#guard (decision (streamed (projected grouped) "i int,q int")).isNone
#guard (decision (streamed grouped "c int,q int")).isNone
#guard (decision (function (grouped ++ " INTO STRICT q,p; RETURN NEXT"))).isNone
#guard (decision (function (grouped ++ " INTO STRICT p,q; RETURN NEXT") "p text,q int")).isNone
#guard (decision (stored grouped |>.replace "VALUES(p,q)" "VALUES(q,p)")).isNone
#guard (decision (streamed grouped |>.replace "UPDATE d" "UPDATE pg_class") empty empty).isNone
#guard supportedSource "{\"tables\":[],\"rawModeVariables\":[],\"plpgsqlCompositeTypes\":[]}"
#guard !supportedSource "{\"tables\":[],\"languageRoutineState\":{}}"

end SQLean.Tests.PLMutationRows
