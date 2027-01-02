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

private def failure (catalog sql : String) : Option String := do
  let .routine r ← (Advanced.parse sql).toOption | none
  let site ← SQLean.SuppliedRowWrapper.site? catalog r
  return (← site.refute?).issue.code

private def twin := table.replace "int8_tbl" "wrapper_twin"
private def siblings := installed.replace table (table ++ "," ++ twin)
private def different := wrapper.replace "t int8_tbl" "t wrapper_twin"
private def wrong := wrapper.replace "ret1 int8" "ret1 boolean"

-- Two equal layouts still denote different input types. The failed
-- lookup precedes the independent return-type check.
#guard failure siblings different == some "postgresql.42883"
#guard failure siblings (different.replace "ret1 int8" "ret1 boolean") == some "postgresql.42883"
#guard failure siblings (different.replace "project(t) offset 0" "project($1)") == some "postgresql.42883"
#guard failure installed wrong == some "postgresql.42P13"
#guard failure (installed.replace "project" "renamed") (wrong.replace "project" "renamed") ==
  some "postgresql.42P13"

-- Use the declared helper result after checking its field assignment.
-- The projected integer field itself would otherwise fit the wrapper.
#guard failure (installed.replace "returns int8" "returns text") wrapper == some "postgresql.42P13"
#guard failure (installed.replace "bigint" "integer") wrong == some "postgresql.42P13"
#guard (failure (installed.replace "bigint" "integer") wrapper).isNone
#guard (failure (installed.replace "returns int8" "returns integer") wrapper).isNone
#guard (failure installed (wrapper.replace "ret1 int8" "ret1 integer")).isNone
#guard (failure installed wrapper).isNone

-- Decline an unresolved parameter, competing overload, hidden table,
-- invalid helper, attribute, recursive call or stock function.
#guard (failure installed different).isNone
#guard (failure installed (wrong.replace "project(t)" "project($2)")).isNone
#guard (failure installed (wrong.replace "project(t)" "project(x)")).isNone
#guard (failure (schema []) wrong).isNone
#guard (failure (schema [helper,helper.replace "t int8_tbl" "t wrapper_twin"]) wrong).isNone
#guard (failure (installed.replace "public.project" "other.project") wrong).isNone
#guard (failure (installed.replace "t.q2" "t.missing") wrong).isNone
#guard (failure (installed.replace "returns int8" "returns boolean") wrong).isNone
#guard (failure (installed.replace "project" "q2") (wrong.replace "project" "q2")).isNone
#guard (failure (installed.replace "project" "wrap") (wrong.replace "project" "wrap")).isNone
#guard (failure (installed.replace "project" "pg_column_size") (wrong.replace "project" "pg_column_size")).isNone
#guard (failure installed (wrong.replace "offset 0" "offset 1")).isNone

end SQLean.Tests.SuppliedRowWrapper
