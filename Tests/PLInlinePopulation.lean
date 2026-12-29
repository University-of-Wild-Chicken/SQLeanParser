import SQLean.PLpgSQL.InlinePopulation

namespace SQLean.Tests.PLInlinePopulation
open PLpgSQL.InlinePopulation Advanced

private def col (t : TypeName) : MaterializationContract.StoredColumn :=
  ⟨"id",⟨t,[]⟩,true,none⟩

#guard cell (col .smallInt) (some "-32768")
#guard !cell (col .smallInt) (some "32768")
#guard cell (col .int) (some "2147483647")
#guard !cell (col .int) (some "-2147483649")
#guard cell (col .bigInt) (some "9223372036854775807")
#guard !cell (col .bigInt) (some "-9223372036854775809")
#guard cell (col .int) none
#guard !cell {col .int with nullable := false} none
#guard !cell (col .int) (some "01")
#guard !cell (col .int) (some "-0")

private def first := "EXPLAIN ANALYZE SELECT * INTO TABLE t FROM src"
private def second := "EXPLAIN ANALYZE CREATE TABLE y AS SELECT * FROM t WITH NO DATA"
private def body := PLProgram.executeSQL (.runtime (.literal (.text first))) [] .discard
  (.executeSQL (.runtime (.literal (.text second))) [] .discard .done)
#guard parseBody 3 body == some [⟨"src","t",none⟩,⟨"t","y",some false⟩]
#guard (parseBody 2 body).isNone
#guard (command? (first ++ "; SELECT 1")).isNone
#guard (command? "EXPLAIN ANALYZE SELECT * INTO TABLE t FROM pg_class").isNone
#guard (command? (first ++ " WHERE false")).isNone
#guard (command? "EXPLAIN SELECT * INTO TABLE t FROM src").isNone
#guard (command? "EXPLAIN ANALYZE SELECT * INTO TEMP TABLE t FROM src").isNone
#guard command? "EXPLAIN ANALYZE CREATE TABLE t AS SELECT * FROM src" == some ⟨"src","t",some true⟩

end SQLean.Tests.PLInlinePopulation
