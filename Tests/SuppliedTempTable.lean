import SQLean.SuppliedTempTable

namespace SQLean.Tests.SuppliedTempTable
open Advanced

private def tables :=
  r#"[{"name":"numbers","columns":[{"name":"n","type":"bigint","nullable":false},
          {"name":"label","type":"name","nullable":true}]},
       {"name":"float8_tbl","columns":[{"name":"v","type":"int","nullable":true}]}]"#
private def bare := "{\"tables\":" ++ tables ++ "}"
private def closed := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private inductive Outcome where
  | unparsed | held | duplicate
  | created (name : String) (columns : List (String × String × Bool))
      (copied : Option String) (hidden : List String) (onCommit : Option String)
  deriving BEq

private def observe (env sql : String) : Outcome := Id.run do
  let .ok (.createTable _) := Advanced.parse sql | return .unparsed
  let some c := SQLean.SuppliedTempTable.parsePostgreSQL? env sql | return .held
  match c.decision with
  | .duplicate _ => return .duplicate
  | .created ok =>
    let cols := ok.added.columns.map fun f => (f.name,f.type.toSql,f.nullable.getD true)
    let hidden := ok.step.result.tables.filterMap fun t =>
      if t.schema == some "public" && !t.exposeUnqualified then some t.name else none
    return .created ok.added.name cols (c.input.source.map (·.name)) hidden
      (ok.step.result.storage.stored.head?.bind (·.onCommit))

private def shadow := "CREATE TEMP TABLE FLOAT8_TBL(f1 float8)"
private def copied := "CREATE TEMP TABLE cp (LIKE numbers)"
private def fields := [("n","BIGINT",false),("label","NAME",true)]
private def fresh := Outcome.created "float8_tbl" [("f1","DOUBLE PRECISION",true)] none ["float8_tbl"] none

#guard observe bare shadow == fresh
#guard observe closed shadow == fresh
#guard observe closed (shadow ++ " ON COMMIT PRESERVE ROWS") == fresh
#guard observe bare copied == .created "cp" fields (some "numbers") [] none
#guard observe closed "CREATE TEMP TABLE pg_temp.cp (LIKE public.numbers) ON COMMIT DROP" ==
  .created "cp" fields (some "numbers") [] (some "drop")
#guard observe closed "CREATE TEMP TABLE numbers (LIKE numbers) ON COMMIT DELETE ROWS" ==
  .created "numbers" fields (some "numbers") ["numbers"] (some "delete")
#guard observe bare "CREATE TEMP TABLE t (i int NOT NULL, d date NULL)" ==
  .created "t" [("i","INTEGER",false),("d","DATE",true)] none [] none
#guard observe bare "CREATE TEMP TABLE t (a text, A int)" == .duplicate
#guard observe closed "CREATE TEMP TABLE numbers (x int, x float8)" == .duplicate

-- A duplicate is conclusive only if the declarations and destination resolve.
#guard observe closed "CREATE TEMP TABLE t (a unknown_type, a text)" == .held
#guard observe bare "CREATE TEMP TABLE public.t (a int, a text)" == .held
#guard observe bare "CREATE TEMP TABLE t (ctid int)" == .held
#guard observe bare "CREATE TEMP TABLE pg_class (a int)" == .held
#guard observe bare "CREATE TABLE t (LIKE numbers)" == .held
#guard observe bare "CREATE TEMP TABLE t (LIKE absent)" == .held
#guard observe bare "CREATE TEMP TABLE t (LIKE other.numbers)" == .held
#guard observe bare "CREATE TEMP TABLE t (LIKE numbers INCLUDING ALL)" == .held
#guard observe closed "CREATE TEMP TABLE t (LIKE numbers, v int)" == .held
#guard observe closed "CREATE TEMP TABLE IF NOT EXISTS numbers (v int)" == .held
#guard observe closed "CREATE TEMP TABLE t (a numbers[])" == .held
#guard observe (bare.replace "\"n\"" "\"xmin\"") copied == .held
#guard observe (bare.replace "\"tables\":" r#""tableStorage":{},"tables":"#) copied == .held
#guard observe (bare.replace "\"columns\":" r#""exposeUnqualified":false,"columns":"#) copied == .held
#guard observe (closed.replace "\"public\"" "\"another\"") shadow == .held
#guard observe (closed.replace "[]" r#"["CREATE FUNCTION public.f() RETURNS int LANGUAGE sql AS 'SELECT 1'"]"#)
  shadow == .held

end SQLean.Tests.SuppliedTempTable
