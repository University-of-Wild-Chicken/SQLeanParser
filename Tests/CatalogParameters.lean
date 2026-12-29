import SQLean.AdvancedParser
import SQLean.InitialCatalog.CatalogSelect

namespace SQLean.Tests.CatalogParameters
open InitialCatalog.CatalogSelect SelectContract

private def outcome (sql : String) : String × List ScalarType := Id.run do
  let .ok (.query q) := Advanced.parse sql | return ("parse",[])
  let some c := extended? q | return ("outside",[])
  match c.result with
  | .error state => return (state,[])
  | .ok cols => return ("valid",cols.map (·.type.base))

#guard outcome "SELECT pg_function_is_visible(oid) FROM pg_proc" == ("valid",[.bool])
#guard outcome "SELECT pg_catalog.pg_get_function_sqlbody(p.oid) FROM pg_catalog.pg_proc p" ==
  ("valid",[.text])
#guard outcome "SELECT oid FROM pg_proc WHERE oid='pg_catalog.txid_current()'::regprocedure" ==
  ("valid",[.catalogAtom .oid])
#guard outcome "SELECT proargtypes::oid[]::int[] FROM pg_proc" == ("valid",[.array .int32])
#guard outcome "SELECT oid FROM pg_type WHERE oid='public.xml'::regtype" == ("42704",[])
#guard outcome "SELECT oid FROM pg_proc WHERE oid='public.inspect_fn(integer)'::regprocedure" ==
  ("42883",[])
#guard outcome "SELECT oid FROM pg_proc WHERE oid='pg_catalog.txid_current(integer)'::regprocedure" ==
  ("outside",[])

-- A percent sign in actual SQL does not introduce a host-language parameter.
-- Resolve operands in order, including whole rows, before testing the symbol.
#guard outcome "SELECT oid FROM pg_type WHERE typname=%s" == ("42703",[])
#guard outcome "SELECT oid FROM pg_type s WHERE typname=%s" == ("42883",[])
#guard outcome "SELECT t.oid FROM pg_type t WHERE t.oid=%other::regclass" == ("42703",[])
#guard outcome "SELECT a.oid FROM pg_type a JOIN pg_proc b ON true WHERE oid=%s" == ("42702",[])
#guard outcome "SELECT oid FROM pg_type WHERE 'public.xyz'::regtype=%s" == ("42704",[])
#guard outcome "SELECT oid FROM pg_type WHERE oid OPERATOR(pg_catalog.%%) oid" == ("42883",[])
#guard outcome "SELECT oid FROM pg_type WHERE oid OPERATOR(pg_catalog.&&) oid" == ("outside",[])
#guard outcome "SELECT oid FROM pg_type" == ("outside",[])

-- Exact integer masks and correlated filters keep their local bindings.
#guard outcome "SELECT indoption[0] & 8 FROM pg_index" == ("valid",[.int32])
#guard outcome "SELECT count(*) FILTER (WHERE EXISTS(SELECT FROM pg_depend WHERE refobjid=t.oid)) FROM pg_type t" ==
  ("valid",[.int64])
#guard outcome "SELECT typname, count(*) FILTER (WHERE EXISTS(SELECT FROM pg_depend WHERE refobjid=t.oid)) FROM pg_type t" ==
  ("42803",[])
#guard outcome "SELECT oid FROM pg_type WHERE oid='uninstalled_schema.bar'::regtype" ==
  ("3F000",[])
#guard outcome "SELECT oid FROM pg_type WHERE oid='pg_catalog.nosuchtypezz'::regtype" ==
  ("outside",[])  -- already handled by the original checker

#guard outcome "SELECT current_setting('is_superuser')::pg_catalog.bool FROM pg_class" ==
  ("valid",[.bool])
#guard outcome "SELECT ARRAY[attnum,attrelid::bigint] FROM pg_attribute" ==
  ("valid",[.array .int64])
#guard outcome "SELECT ARRAY[attname::text,format_type(atttypid,atttypmod)] FROM pg_attribute" ==
  ("valid",[.array .text])
#guard outcome "SELECT proargmodes::text[] FROM pg_proc" == ("valid",[.array .text])
#guard outcome "SELECT oprnegate BETWEEN 1 AND 12000 FROM pg_operator" == ("valid",[.bool])

end SQLean.Tests.CatalogParameters
