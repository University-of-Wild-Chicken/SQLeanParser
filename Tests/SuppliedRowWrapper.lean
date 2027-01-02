import SQLean.SuppliedRowWrapper

namespace SQLean.Tests.SuppliedRowWrapper

private def table := r#"{"name":"int8_tbl","columns":[{"name":"q1","type":"bigint"},{"name":"q2","type":"bigint"}]}"#
private def helper := "create function public.project(t int8_tbl) returns int8 language sql immutable as 'select t.q2'"
private def schema (defs : List String) : String := "{\"tables\":[" ++ table ++
  r#"],"routineRegistry":{"searchPath":["public"],"definitions":"# ++ (Lean.toJson defs).compress ++ "}}"
private def installed := schema [helper]
private def wrapper := "create function wrap(t int8_tbl) returns table(ret1 int8) language sql immutable as 'select project(t) offset 0'"

private def resolves (catalog sql : String) : Option (String × String × String) := do
  let .routine r ← (Advanced.parse sql).toOption | none
  let cert ← SQLean.SuppliedRowWrapper.check? catalog r
  return (cert.call.callee,cert.ctx.field,cert.output.name)

#guard resolves installed wrapper == some ("project","q2","ret1")
#guard resolves installed (wrapper.replace "project(t) offset 0" "project($1)") == some ("project","q2","ret1")
#guard resolves (installed.replace "t.q2" "t.q1") wrapper == some ("project","q1","ret1")
#guard (resolves (schema []) wrapper).isNone
#guard (resolves (schema [helper, helper.replace "project" "other"]) wrapper).isNone
#guard (resolves (installed.replace "t.q2" "t.missing") wrapper).isNone
#guard (resolves (installed.replace "t.q2" "t.q2 + 1") wrapper).isNone
#guard (resolves (installed.replace "public.project" "private.project") wrapper).isNone
#guard (resolves (installed.replace "project" "q2") (wrapper.replace "project" "q2")).isNone
#guard (resolves (installed.replace "project" "pg_column_size") (wrapper.replace "project" "pg_column_size")).isNone
#guard (resolves (installed.replace "project" "wrap") (wrapper.replace "project" "wrap")).isNone
#guard (resolves installed (wrapper.replace "project(t)" "project($2)")).isNone
#guard (resolves installed (wrapper.replace "ret1 int8" "ret1 boolean")).isNone
#guard (resolves installed (wrapper.replace "offset 0" "offset 1")).isNone

end SQLean.Tests.SuppliedRowWrapper
