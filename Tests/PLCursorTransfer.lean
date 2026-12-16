import SQLean.PLpgSQL.CursorTransfer
import SQLean.PLpgSQL.DatabaseLocale

namespace SQLean.Tests.PLCursorTransfer
open PLpgSQL.CursorTransfer

#guard clean "x-54d 90kBfoo -22 -33kB 24-31 foo1_1 1kg 12.34" ==
  "x-54d NkBfoo N -NkB NN foo1_1 1kg N.N"
#guard shorten "en Foreign File: /a/b.x Foreign File: /c/d.z" == "en Foreign File: .../d.z"
#guard shorten "Foreign File: x/Foo.csv" == "Foreign File: x/Foo.csv"
#guard filterLine none == some none
#guard filterLine (some "Planning:") == none
#guard filterLine (some "  Buffers: hit=1") == none
#guard filterLine (some "Buffers: hit=1") == some (some "Buffers: hit=N")
#guard accumulate (some "") [some "[1,2,",some "null, -32]"] == some "[0,0,null, -0]"
#guard accumulate (some "") [some "true",none,some "false"] == none
#guard (Head.concat "explain ").bind none == none
#guard (Head.format "explain ").bind none == some "explain "

private def unordered : Rows := ⟨[some (.int 3),none,some (.int 1)],none,true⟩
private def ascending := {unordered with order := some ⟨false,true⟩}
private def descending := {unordered with order := some ⟨true,false⟩}
#guard ascending.lines == [none,some "1",some "3"]
#guard descending.lines == [some "3",some "1",none]
#guard planLines? .memo unordered == some ["Values Scan on \"*VALUES*\" (actual rows=3 loops=N)"]
#guard (planLines? .memo ascending).isNone
#guard (planLines? .parallel descending).isNone
#guard (planLines? .merge descending).any (·.contains "  Sort Method: quicksort  Memory: xxx")

end SQLean.Tests.PLCursorTransfer

namespace SQLean.Tests.PLDatabaseLocale
open PLpgSQL.DatabaseLocale

private def en : Database := ⟨"postgres","UTF8","i","C","POSIX",some "en-US"⟩
private def system := {en with provider := "c", icu := none}

#guard (Plan.mk "example" .icu).command en ==
  some "CREATE COLLATION example (provider = icu, locale = 'en-US');"
#guard (Plan.mk "example" .icu).command system ==
  some "CREATE COLLATION example (provider = icu, locale = 'C');"
#guard (Plan.mk "example" .libc).command en ==
  some "CREATE COLLATION example (locale = 'C');"
#guard (Plan.mk "example" .components).command en ==
  some "CREATE COLLATION example (lc_collate = 'C', lc_ctype = 'POSIX');"
#guard ((Plan.mk "example" .icu).command {en with icu := none}).isNone

private def resolve? (db : Database) (sql : String) : Option String := do
  let .doBlock body ← (Advanced.parse sql).toOption | none
  let _ ← certify body
  evaluate body db

private def exampleBlock (column : String) :=
  "DO $$BEGIN EXECUTE 'CREATE COLLATION example (locale = ' || quote_literal((SELECT " ++
  column ++ " FROM pg_database WHERE datname = current_database())) || ');'; END$$"

#guard resolve? en (exampleBlock "datcollate") == (Plan.mk "example" .libc).command en
#guard (resolve? en (exampleBlock "datctype")).isNone
#guard (resolve? en (exampleBlock "datcollate || datctype")).isNone

end SQLean.Tests.PLDatabaseLocale
