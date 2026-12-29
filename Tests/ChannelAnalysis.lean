import SQLean.AdvancedParser
import SQLean.InitialCatalog.ChannelAnalysis

namespace SQLean.Tests.ChannelAnalysis
open Advanced InitialCatalog.ChannelAnalysis

private def analyze (sql : String) : Option Result := do
  check? "copy.catalog" (← (Advanced.parse sql).toOption)

private def projection (sql : String) : Option (Nat × CopyContract.Format) := do
  let .admitted _ proof ← analyze sql | none
  return (proof.checked.columns.length,proof.checked.format.format)

private def missing (sql : String) : Option ConstraintRef := do
  let .missing id ← analyze sql | none
  return id

#guard projection "COPY pg_class TO STDOUT" == some (33,.text)
#guard projection "COPY pg_catalog.pg_class TO STDOUT" == some (33,.text)
#guard projection "COPY postgres.pg_catalog.pg_namespace TO STDOUT" == some (4,.text)
#guard missing "COPY pg_catalog.q TO STDOUT" == some ⟨"q",some "pg_catalog",none⟩
#guard missing "COPY postgres.public.q TO STDOUT" == some ⟨"q",some "public",some "postgres"⟩
#guard missing "COPY public.pg_class TO STDOUT" == some ⟨"pg_class",some "public",none⟩
#guard (analyze "COPY other.public.q TO STDOUT").isNone
#guard (analyze "COPY private.q TO STDOUT").isNone
#guard (analyze "COPY pg_catalog.pg_stat_activity TO STDOUT").isNone
#guard (analyze "COPY pg_catalog.pg_type TO STDOUT").isNone
#guard (analyze "COPY pg_class (relname) TO STDOUT").isNone
#guard (analyze "COPY pg_class FROM STDIN").isNone
#guard (analyze "COPY pg_class TO PROGRAM 'unavailable'").isNone

-- These tests only parse the SQL and derive static descriptors.
#guard projection "COPY (SELECT) TO PROGRAM ''" == some (0,.text)
#guard projection "COPY (SELECT) TO PROGRAM 'demo --arg'" == some (0,.text)
#guard projection "COPY (SELECT) TO '/tmp/../t'" == some (0,.text)
#guard projection "COPY (SELECT) TO '/tmp/x' WITH (FORMAT csv)" == some (0,.csv)
#guard projection "COPY (SELECT 1) TO PROGRAM 'unavailable'" == some (1,.text)
#guard projection "COPY (SELECT 9 AS n) TO '/example' WITH (FORMAT csv)" == some (1,.csv)
#guard (analyze "COPY (SELECT 1) TO 'relative'").isNone
#guard (analyze "COPY (SELECT 1/0) TO PROGRAM 'opaque'").isNone
#guard (analyze "COPY (SELECT 1 FROM abc) TO PROGRAM 'opaque'").isNone
#guard (analyze "COPY (SELECT 2147483648) TO PROGRAM 'opaque'").isNone
#guard (analyze "COPY (SELECT 1) TO PROGRAM 'opaque' WITH (FREEZE)").isNone
#guard (analyze "COPY (SELECT 1) TO PROGRAM 'opaque' WITH (FORMAT csv, HEADER)").isNone

end SQLean.Tests.ChannelAnalysis
