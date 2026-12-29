import SQLean.InitialCatalog.SearchStock
import SQLean.AdvancedParser

namespace SQLean.Tests.SearchStock
open InitialCatalog.SearchStock

private def result (sql : String) : Option (String × List (Name × List Name)) := do
  let .ok (.textSearch cmd) := Advanced.parse ("ALTER TEXT SEARCH CONFIGURATION " ++ sql) | none
  let c ← mapping? cmd
  if c.issue.isSome && c.before != c.after then none
  return (c.issue.getD "00000",c.after)

private def status (sql : String) := (result sql).map Prod.fst
private def chain (sql t : String) := (result sql).bind fun (_,ms) => ms.lookup t

#guard configurations.length == 29 && dictionaries.length == 29
#guard configurations.all fun (n,_,_) =>
  status ("\"" ++ n ++ "\" ADD MAPPING FOR email WITH simple") == some "23505"
#guard chain "pg_catalog.hindi DROP MAPPING IF EXISTS FOR blank" "asciiword" == some ["english_stem"]
#guard chain "hindi DROP MAPPING IF EXISTS FOR blank" "word" == some ["hindi_stem"]
#guard chain "russian ALTER MAPPING FOR word WITH simple" "asciihword" == some ["english_stem"]
#guard chain "arabic ADD MAPPING FOR blank, blank WITH simple, arabic_stem" "blank" ==
  some ["simple","arabic_stem"]
#guard chain "simple ALTER MAPPING FOR word WITH simple, simple" "word" == some ["simple","simple"]
#guard chain "english ALTER MAPPING REPLACE english_stem WITH pg_catalog.simple" "asciiword" == some ["simple"]
#guard chain "english ALTER MAPPING FOR word REPLACE english_stem WITH simple" "asciiword" == some ["english_stem"]
#guard status "english DROP MAPPING FOR word,blank" == some "42704"
#guard status "english DROP MAPPING FOR word,word" == some "00000"
#guard status "english ADD MAPPING FOR \"Word\" WITH missing" == some "22023"
#guard status "english ADD MAPPING FOR word WITH missing" == some "42704"
#guard status "english ALTER MAPPING FOR word WITH public.simple" == some "42704"
#guard status "english ALTER MAPPING FOR word WITH custom.simple" == none
#guard status "custom.english DROP MAPPING FOR word" == none
#guard status "public.english DROP MAPPING FOR word" == none
#guard status "absent DROP MAPPING FOR word" == none

private def description (sql : String) : Option (String × Nat × String × Option String) := do
  let .ok (.catalogObject cmd) := Advanced.parse ("COMMENT ON TEXT SEARCH " ++ sql) | none
  let c ← comment? cmd
  return (c.address.catalog,c.address.oid,c.prior,c.after)

#guard description "CONFIGURATION pg_catalog.english IS 'new'" ==
  some ("pg_ts_config",13267,"configuration for english language",some "new")
#guard description "DICTIONARY yiddish_stem IS NULL" ==
  some ("pg_ts_dict",13308,"snowball stemmer for yiddish language",none)
#guard description "PARSER pg_catalog.default IS ''" ==
  some ("pg_ts_parser",3722,"default word parser",none)
#guard description "TEMPLATE snowball IS 'snowball stemmer'" ==
  some ("pg_ts_template",13253,"snowball stemmer",some "snowball stemmer")
#guard description "DICTIONARY public.english_stem IS NULL" == none
#guard description "CONFIGURATION \"English\" IS 'unknown'" == none

end SQLean.Tests.SearchStock
