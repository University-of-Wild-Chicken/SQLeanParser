import SQLean.InitialCatalog.ControlSequences
import SQLean.AdvancedParser

namespace SQLean.Tests.ControlSequences
open InitialCatalog.ControlSequences

private def result (sql : String) (reason := "sequence.catalog") : String := Id.run do
  let .ok (.sequenceDDL cmd) := Advanced.parse sql | return "parse"
  let some c := check? reason cmd | return "outside"
  if let some d := c.issue then return (d.code.dropPrefix "postgresql.").toString
  match c.evidence with
  | .installed _ _ row .. =>
    return s!"{row.params.type.sql}/{row.params.start}/{row.params.last}/{row.params.called}"
  | _ => return if c.unchanged then "skipped" else "unexpected"

private def create (opts : String) := result ("CREATE SEQUENCE new_counter " ++ opts)

#guard create "AS int2" == "smallint/1/1/false"
#guard create "AS int4 START 2 RESTART 5" == "integer/2/5/false"
#guard create "AS int8 INCREMENT -3" == "bigint/-1/-1/false"
#guard create "AS int2 MAXVALUE 32768" == "22023"
#guard create "AS public.int8" == "42704"
#guard create "AS absent_schema.my_type" == "3F000"
#guard create "AS pg_catalog.float8" == "22023"
#guard create "AS _int4" == "22023"
#guard create "OWNED BY nowhere.t.i" == "3F000"
#guard create "OWNED BY other.i OWNED BY bad" == "42601"
#guard create "START 1.5 CACHE 0" == "22P02"
#guard create "INCREMENT 0 START 1.5" == "22023"
#guard create "INCREMENT 0 AS absent" == "42704"
#guard create "START 1.25 INCREMENT 9223372036854775808" == "22003"
#guard create "CACHE 9223372036854775808.0" == "22P02"
#guard create "CACHE 18446744073709551616.0" == "22003"
#guard create "CACHE 1.25 CYCLE CYCLE LOGGED" == "42601"
#guard create "CACHE 1.25 LOGGED CYCLE CYCLE" == "XX000"
#guard create "START 1.25 SEQUENCE NAME next_counter" == "42601"
#guard result "CREATE SEQUENCE IF NOT EXISTS new_counter CACHE 1.25" == "22P02"
#guard result "ALTER SEQUENCE IF EXISTS public.unknown_counter CACHE 0" == "skipped"
#guard result "ALTER SEQUENCE IF EXISTS nowhere.unknown_counter INCREMENT 0" == "skipped"
#guard result "CREATE TEMP SEQUENCE public.bad" == "42P16"
#guard result "CREATE UNLOGGED SEQUENCE pg_temp.bad" == "42P16"

-- Preserve earlier decisions and leave unrepresented namespaces open.
#guard result "CREATE SEQUENCE new_counter AS int2" "sequence.namespace" == "outside"
#guard create "AS smallint" == "outside"
#guard result "CREATE SEQUENCE IF NOT EXISTS q CACHE 0" == "outside"
#guard result "CREATE SEQUENCE pg_catalog.new_counter AS int8" == "outside"
#guard result "ALTER SEQUENCE IF EXISTS pg_catalog.pg_class CACHE 0" == "outside"
#guard result "ALTER SEQUENCE IF EXISTS pg_temp.x START 42" == "outside"
#guard result "CREATE SEQUENCE new_counter AS information_schema.sql_identifier" == "outside"

end SQLean.Tests.ControlSequences
