import SQLean.SuppliedExplainFilter

namespace SQLean.Tests.SuppliedExplainFilter
open SQLean.SuppliedExplainFilter

private def tables := r#"{"tables":[{"name":"items","columns":[{"name":"id","type":"int"},{"name":"val","type":"bigint"}]}]}"#
private def schema (defs : List String) : String :=
  (tables.dropEnd 1).toString ++ r#","routineRegistry":{"searchPath":["public"],"definitions":"# ++
  (Lean.toJson defs).compress ++ "}}"

private def plain := "create function public.lines(text) returns setof text language plpgsql as $$declare ln text; begin for ln in execute $1 loop return next ln; end loop; end;$$"
private def memo := "create function public.stats(q text, hide bool) returns setof text language plpgsql as $$declare ln text; begin for ln in execute format('" ++ lead ++ "%s', q) loop if hide=true then ln:=regexp_replace(ln, '1','X'); end if; return next ln; end loop; end;$$"
private def json := r#"create function public.as_json(text) returns jsonb language plpgsql as $$declare d text:=''; ln text; begin for ln in execute $1 loop ln:=regexp_replace(ln,'\m\d+\M','0','g'); d:=d||ln; end loop; return d::jsonb; end;$$"#
private def sql := "select * from items"
private def project := "select val from items where id = $1"
private def generic := "explain (generic_plan) " ++ project
private def conflict := "explain (generic_plan, analyze) " ++ project
private def call (arg : String) := "select lines('" ++ arg ++ "')"
private def query := call ("explain " ++ sql)
private def pretty := "select jsonb_pretty(as_json('explain (format json) select * from items') #- '{0,Plan,Sort Key}')"
private def run (defs : List String) (source : String) : Option (String × String × Option String) := do
  let .query q ← (Advanced.parse source).toOption | none
  let c ← check? (schema defs) q
  return (c.site.output.name,c.site.command,c.checked.sqlstate)

private def inferred (s source : String) : Bool := Id.run do
  let some (.explain opts q) := (Advanced.parse source).toOption | return false
  return (SuppliedGenericExplain.check? s opts q).isSome

#guard inferred tables generic
#guard inferred (schema []) generic
#guard inferred tables (generic.replace "generic_plan" "generic_plan, format json")
#guard !inferred (schema [plain]) generic
#guard !inferred tables ("explain " ++ project)
#guard !inferred tables conflict
#guard !inferred tables (generic.replace "generic_plan" "generic_plan off")
#guard !inferred tables (generic.replace "id =" "val =")
#guard !inferred tables (generic.replace "id =" "missing =")
#guard !inferred tables (generic.replace "$1" "$2")
#guard !inferred tables (generic.replace "val" "$1")
#guard !inferred tables (generic.replace "val" "missing")
#guard run [plain] query == some ("lines","explain " ++ sql,none)
#guard run [plain,memo,json] (call generic) == some ("lines",generic,none)
#guard run [plain] (call conflict) == some ("lines",conflict,some "22023")
#guard run [memo] ("select stats('" ++ sql ++ "',false) as s") == some ("s",lead ++ sql,none)
#guard run [json] pretty == some ("jsonb_pretty","explain (format json) select * from items",none)
#guard run [json] "select as_json('explain (format json) select * from items') #> '{0,Plan}'" ==
  some ("?column?","explain (format json) select * from items",none)
#guard run [plain] "select true as ok from lines('explain select * from items') l where l ~ 'x'" ==
  some ("ok","explain select * from items",none)
#guard (run [] query).isNone
#guard (run [plain,plain] query).isNone
#guard (run [plain.replace "lines" "_items"] (query.replace "lines" "_items")).isNone
#guard (run [plain.replace "public." "other."] query).isNone
#guard (run [plain.replace "$1" "$2"] query).isNone
#guard (run [plain.replace "return next ln" "return next 'x'"] query).isNone
#guard (run [plain.replace "setof text" "setof integer"] query).isNone
#guard (run [plain] (call "explain select * from absent")).isNone
#guard (run [plain] (call "explain select from")).isNone
#guard (run [plain] (call "explain select $1")).isNone
#guard (run [plain] (call "explain select * from items; select 1")).isNone
#guard (run [plain] (call (conflict.replace "id =" "missing ="))).isNone
#guard (run [plain] (query.replace "')" "' || '')")).isNone
#guard (run [memo.replace "%s" "%I"] "select stats('select * from items',false)").isNone
#guard (run [memo] "select stats('select * from items')").isNone
#guard (run [json] (pretty.replace "format json" "format text")).isNone
#guard (run [json] (pretty.replace "0,Plan" "0,,Plan")).isNone
#guard (run [json.replace "d||ln" "ln||d"] pretty).isNone

end SQLean.Tests.SuppliedExplainFilter
