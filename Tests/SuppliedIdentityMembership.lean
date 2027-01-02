import SQLean.SuppliedIdentityMembership

namespace SQLean.Tests.SuppliedIdentityMembership

private def integer := "CREATE FUNCTION public.echo_i(int) RETURNS int AS $$ BEGIN RETURN $1; END; $$ LANGUAGE plpgsql STABLE"
private def textHelper := "CREATE FUNCTION public.echo_s(text) RETURNS text AS $$ BEGIN RETURN $1; END; $$ LANGUAGE plpgsql STABLE"
private def schema (defs : List String) : String :=
  r#"{"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":"# ++ (Lean.toJson defs).compress ++ "}}"
private def both := schema [integer,textHelper]
private def membership (catalog sql : String) : Option (String × Bool × Option Bool) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let c ← SQLean.SuppliedIdentityMembership.check? catalog q
  return (c.column.name,c.column.type.nullable,c.value)

private def call := "SELECT echo_i(1) IN (NULL,2,1)"
#guard membership both call == some ("?column?", false, some true)
#guard membership (schema [integer]) "SELECT echo_i(1) NOT IN (2,1,NULL)" ==
  some ("?column?", false, some false)
#guard membership both "SELECT echo_i(NULL::int) NOT IN (1,2)" == some ("?column?", true, none)
#guard membership both "SELECT echo_i(1) IN (NULL,NULL)" == some ("?column?", true, none)
#guard membership both "SELECT echo_i(1) NOT IN (2,3,NULL)" == some ("?column?", true, none)
#guard membership both "SELECT public.echo_i((-2147483648)::int) IN (NULL,-2147483648) AS exact_hit" ==
  some ("exact_hit", false, some true)
#guard membership (schema [textHelper]) "SELECT echo_s('x') IN ('y','z')" ==
  some ("?column?", false, some false)
#guard membership (schema [textHelper,integer]) "SELECT public.echo_s('x'::text) NOT IN ('X','x ')" ==
  some ("?column?", false, some true)
#guard membership both "SELECT echo_s('a') IN (NULL::text,'b')" == some ("?column?", true, none)
#guard membership both "SELECT echo_s(NULL) IN ('a')" == some ("?column?", true, none)

#guard (membership (schema []) call).isNone
#guard (membership (schema [textHelper]) call).isNone
#guard (membership (schema [integer,integer]) call).isNone
#guard (membership (schema [integer,textHelper.replace "echo_s" "echo_i"]) call).isNone
#guard (membership (schema [integer,integer.replace "echo_i" "another"]) call).isNone
#guard (membership (schema [integer.replace "RETURN $1" "RETURN NULL"]) call).isNone
#guard (membership (schema [integer.replace "STABLE" "VOLATILE"]) call).isNone
#guard (membership (schema [integer.replace "public.echo_i" "other.echo_i"]) call).isNone
#guard (membership both "SELECT echo_i(2147483648) IN (1)").isNone
#guard (membership both "SELECT echo_i(1) IN ('1',2)").isNone
#guard (membership both "SELECT echo_i(1) IN (2,echo_i(1))").isNone
#guard (membership both "SELECT echo_s('x') IN ('x' COLLATE \"C\")").isNone
#guard (membership both (call ++ " WHERE false")).isNone

end SQLean.Tests.SuppliedIdentityMembership
