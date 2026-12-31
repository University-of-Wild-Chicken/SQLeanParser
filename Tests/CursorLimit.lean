import SQLean.SuppliedCursorCall

namespace SQLean.Tests.CursorLimit

private def table := r#"{"name":"int8_tbl","columns":[{"name":"q1","type":"bigint"},{"name":"q2","type":"bigint"}]}"#
private def tables := "{\"tables\":[" ++ table ++ "]}"
private def closed := "{\"tables\":[" ++ table ++
  r#"],"routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private def original := "declare c cursor for select * from int8_tbl limit nochange(3);"

private def excluded (schema sql : String) : Option (String × Nat × Nat) := do
  let .cursor (.declare d) ← (Advanced.parse sql).toOption | none
  let c ← SuppliedCursorCall.exclude? schema d
  return (c.form.callee,c.form.argument,c.columns.length)

#guard excluded closed original == some ("nochange",3,2)
#guard excluded closed "DECLARE k CURSOR WITH HOLD FOR SELECT * FROM int8_tbl t LIMIT missing(0)" ==
  some ("missing",0,2)
#guard excluded closed "DECLARE k CURSOR FOR SELECT * FROM int8_tbl t(a,b) LIMIT missing(2147483647)" ==
  some ("missing",2147483647,2)
#guard (excluded tables original).isNone
#guard (excluded (closed.replace "\"public\"" "\"other\"") original).isNone
#guard (excluded (closed.replace "[]" r#"["CREATE FUNCTION public.other(integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'"]"#)
  original).isNone
#guard (excluded (closed.replace "\"tables\":" r#""cursorState":{"transaction":"active","readOnly":false,"cursors":[]},"tables":"#)
  original).isNone
#guard (excluded (closed.replace "\"q1\"" r#""q1","extra":true"#) original).isNone
#guard (excluded closed (original.replace "int8_tbl" "missing_table")).isNone
#guard (excluded closed (original.replace "nochange" "abs")).isNone
#guard (excluded closed (original.replace "nochange" "public.nochange")).isNone
#guard (excluded closed (original.replace "nochange" "int8_tbl")).isNone
#guard (excluded closed (original.replace "(3)" "(2147483648)")).isNone
#guard (excluded closed (original.replace "(3)" "($1)")).isNone
#guard (excluded closed (original.replace "(3)" "('3')")).isNone
#guard (excluded closed (original.replace "select *" "select q1")).isNone

example (c : SuppliedCursorCall.Exclusion schema d) :
    ∀ p ps s after out, ¬ CursorContract.Transition p c.missing.snapshot.tables ps s (.declare d) after out :=
  fun _ _ _ _ _ => c.noTransition

end SQLean.Tests.CursorLimit
