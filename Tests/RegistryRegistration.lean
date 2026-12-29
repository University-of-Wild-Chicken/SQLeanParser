import SQLean.PLpgSQL.RegistryRegistration

namespace SQLean.Tests.RegistryRegistration
open PLpgSQL.RegistryRegistration
open Lean (Json toJson)

private def identity (prefixName := "") :=
  "CREATE FUNCTION " ++ prefixName ++ "echoing(x anyelement) RETURNS anyelement " ++
  "LANGUAGE plpgsql AS $$ BEGIN RETURN x; END $$"

private def schema (caller : String) (defs : List String) (path := ["pg_catalog","public"]) :=
  Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson caller),("routineRegistry",Json.mkObj [
    ("definitions",toJson defs),("searchPath",toJson path)])]

private def check (src : String) (doc : Json) : Option (String × List Nat × Nat × String) := do
  let ⟨_,c⟩ ← check? doc.compress src
  let row := c.actual.row
  return (row.schema,row.args,row.result,row.source)

private def installed := identity "public."
private def query := "SELECT echoing(3)"
private def context := schema query [installed]
private def registered := some ("public",[2283],2283," BEGIN RETURN x; END ")

#guard check (identity "") context == registered
#guard check installed (schema "SELECT public.echoing(false)" [installed] ["public"]) == registered
#guard check (identity "app.") (schema query [identity "app."] ["pg_catalog","app"]) ==
  some ("app",[2283],2283," BEGIN RETURN x; END ")
-- A rejected call is independent of the installed, correctly compiled body.
#guard check (identity "") (schema "SELECT echoing(NULL)" [installed]) == registered
#guard check (identity "") (schema "SELECT echoing(1,2)" [installed]) == registered
-- Compare the compiled program. The stored text remains the original literal.
#guard check (identity "") (schema query [installed.replace " RETURN x;" " RETURN \"x\";"]) == registered

#guard check (identity "") (schema query []) == none
#guard check (identity "") (schema query [installed,installed]) == none
#guard check (identity "") (schema query [identity "other."]) == none
#guard check (identity "") (schema query [installed] ["public","pg_catalog"]) == none
#guard check (identity "") (schema query [installed.replace "RETURN x" "RETURN NULL"]) == none
#guard check (identity "") (schema query [installed.replace "LANGUAGE" "STRICT LANGUAGE"]) == none
#guard check (identity "") (schema "SELECT another(3)" [installed]) == none
#guard check (identity "") (schema "SELECT echoing(3); SELECT 1" [installed]) == none
#guard check (identity "") (context.setObjVal! "routineInvocationTypes" (toJson ["integer"])) == none
#guard check (identity "") (context.setObjVal! "rawModeVariables" (toJson ["i"])) == none
#guard check (identity "") (Json.mkObj [("tables",.arr #[])]) == none
#guard check (identity "") (Json.mkObj [("tables",.arr #[]),("routineNamedCall",toJson query)]) == none

example (c : Certificate src r doc) :
    c.actual.row.toIdentity = c.registry.row.toIdentity := c.identity.1

example (c : Certificate src r doc) :
    Nonempty (PostgresScript.PLDefinition.StoredPLDefinition src r c.installed.definition
        (some c.state) c.actual.row.source) := c.actual.compiled

end SQLean.Tests.RegistryRegistration
