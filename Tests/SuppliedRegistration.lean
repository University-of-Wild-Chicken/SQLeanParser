import SQLean.PLpgSQL.SuppliedRegistration

namespace SQLean.Tests.SuppliedRegistration
open Lean (Json toJson)

private def tables :=
  r#"[{"name":"int8_tbl","columns":[{"name":"q1","type":"bigint"},{"name":"q2","type":"bigint"}]}]"#
private def snapshot (rows : String) :=
  "{\"tables\":" ++ rows ++ r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#
private def closed := snapshot tables

-- A negative guard must exercise a parsed routine, even on a source mismatch.
private inductive Observation where
  | unparsed | held | installed (signature : Json) | rejected (code : String)
  deriving BEq

private def observeAs (env source parsed : String) : Observation := Id.run do
  let .ok (.routine r) := Advanced.parse parsed | return .unparsed
  let some ⟨_,_,decision⟩ := PLpgSQL.SuppliedRegistration.check? env source r | return .held
  match decision with
  | .accept ok => return .installed ok.report
  | .reject bad => return .rejected bad.diagnostic.code

private def observe (env source : String) := observeAs env source source
private def installed (name : String) (args : List Nat) (result : Json) (many := false) : Observation :=
  .installed (Json.mkObj [("schema","public"),("name",name),("kind","f"),("args",toJson args),
    ("result",result),("set",toJson many)])

private def scalar := "CREATE FUNCTION echo_n(n int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN n; END$$"
private def scan := "CREATE OR REPLACE FUNCTION scan_rows() RETURNS SETOF int8_tbl AS $$ " ++
  "DECLARE r record; q1 bigint := 42; BEGIN FOR r IN SELECT q1,q2 FROM int8_tbl LOOP " ++
  "RETURN NEXT r; END LOOP; END; $$ LANGUAGE plpgsql"

#guard observe closed scalar == installed "echo_n" [23] (toJson 23)
#guard observeAs closed scalar (scalar.replace "RETURN n" "RETURN 0") == .held
#guard observeAs closed scalar (scalar.replace "echo_n" "another_name") == .held
-- The ambiguous q1 affects invocation. The compiled result names the actual row type.
#guard observe closed scan ==
  installed "scan_rows" [] (Json.mkObj [("schema","public"),("name","int8_tbl")]) true
#guard observe closed (scan.replace "SETOF int8_tbl" "SETOF unknown_row") == .held

private def opening (args : String) :=
  "CREATE FUNCTION try_open() RETURNS void AS $$ " ++
  "DECLARE c CURSOR (p1 int, p2 int) FOR SELECT * FROM int8_tbl WHERE q1 = p1 AND q2 = p2; " ++
  "BEGIN OPEN c (" ++ args ++ "); END $$ LANGUAGE plpgsql"

#guard observe closed (opening "p2 := 77, p2 := 42") == .rejected "postgresql.42601"
#guard observe closed (opening "p2 := 77") == .rejected "postgresql.42601"
#guard observe closed (opening "p2 := 77, p1 := 42/0") == installed "try_open" [] (toJson 2278)

private def counting := "CREATE FUNCTION count_rows() RETURNS int4 AS $$ " ++
  "DECLARE c CURSOR FOR SELECT count(*) FROM int8_tbl; n int4; BEGIN OPEN c; " ++
  "FETCH c INTO n; RETURN n; END $$ LANGUAGE plpgsql"

#guard observe closed (counting.replace "n int4;" "n CONSTANT int4 := 0;") == .rejected "postgresql.22005"
#guard observe closed (counting.replace "FETCH c" "FETCH ALL FROM c") == .rejected "postgresql.0A000"
#guard observe closed (counting.replace "count(*)" "count(unknown_column)") == installed "count_rows" [] (toJson 23)

-- The compact profile has no evidence for other destinations or anchored declarations.
#guard observe closed (scalar.replace "echo_n" "pg_temp.echo_n") == .held
#guard observe closed (scalar.replace "echo_n" "abs") == .held
#guard observe closed (scalar.replace "n int" "n unknown_type") == .held
#guard observe closed (scalar.replace "BEGIN" "DECLARE v int8_tbl.q1%TYPE; BEGIN") == .held
#guard observe closed (scalar.replace "BEGIN" "DECLARE v int8_tbl%ROWTYPE; BEGIN") == .held

-- No richer or incompatible snapshot can be silently dropped to get a fresh name.
#guard observe ("{\"tables\":" ++ tables ++ "}") scalar == .held
#guard observe (snapshot "[]") scalar == .held
#guard observe (closed.replace "[\"public\"]" "[\"other\"]") scalar == .held
#guard observe (closed.replace "[]" r#"["CREATE FUNCTION public.echo_n(n int) RETURNS int LANGUAGE sql AS 'SELECT n'"]"#)
  scalar == .held
#guard observe (closed.replace "\"tables\"" "\"extra\":true,\"tables\"") scalar == .held
#guard observe (closed.replace "\"columns\"" "\"exposeUnqualified\":false,\"columns\"") scalar == .held
#guard observe (closed.replace "int8_tbl" "pg_class") scalar == .held
#guard observe (closed.replace "q1" "ctid") scalar == .held

end SQLean.Tests.SuppliedRegistration
