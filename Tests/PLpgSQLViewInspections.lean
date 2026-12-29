import SQLean.PLpgSQL.ViewInspections

namespace SQLean.Tests.PLpgSQLViewInspections
open SelectContract PLpgSQL.ViewInspections

private def key : OutputColumn := ⟨"id",⟨.smallInt,true⟩,none⟩
private def value : OutputColumn := ⟨"val",⟨.json,true⟩,none⟩
private def bits : OutputColumn := ⟨"b",⟨.bit [],true⟩,none⟩

#guard display (.numeric [5]) == "numeric(5,0)"
#guard display (.negativeScaleNumeric 4 2) == "numeric(4,-2)"
#guard display (.array (.timestampTZ [3])) == "timestamp(3) with time zone[]"
#guard display (ScalarType.array (.varchar [8])).unmodified == "character varying[]"
#guard formatType (.bit []) == "\"bit\""
#guard formatType (.bit [1]) == "bit(1)"
#guard display (.bit []) == "bit"
#guard concreteType (storedType (.bit [])) == some (.bit [])
#guard concreteType (storedType (.array (.bit []))) == some (.array (.bit []))
#guard registered (install "probe" [key,value,bits]) "probe"
#guard !registered (install "probe" [key,key]) "probe"
#guard !registered (install "probe" [value]) "other"
#guard !registered (install "pg_attribute" [value]) "pg_attribute"
#guard !registered (release (install "probe" [key]) "probe") "probe"
#guard !exposed ⟨"x",⟨.catalogAtom .voidResult,true⟩,none⟩
#guard (read? .typeName []).isNone
#guard (read? .firstRow [key,value]).map Subtype.val == some [key]
#guard (read? .orderedValues [key,value]).map Subtype.val == some [value]
#guard (read? .orderedValues [value,key]).isNone
#guard (read? .orderedValues [{value with name := "id"},value]).isNone
#guard (read? (.records "id") [key,value]).isNone
#guard (read? (.records "t") [key,value]).map Subtype.val == some [key,value]

example {p r source} (c : Certificate p r source) :
    (indexes c.site c.columns).mapM (fun i => c.columns[i]?) = some c.seen :=
  selected c.reads

end SQLean.Tests.PLpgSQLViewInspections
