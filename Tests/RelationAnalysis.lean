import SQLean.AdvancedParser
import SQLean.InitialCatalog.RelationAnalysis

namespace SQLean.Tests.RelationAnalysis
open Advanced InitialCatalog.RelationAnalysis

private def lookup (reason sql : String) : Option Result := do
  check? reason (← (Advanced.parse sql).toOption)

private def verdict (reason sql : String) : Option (Stage × String) := do
  let hit ← lookup reason sql
  return (hit.stage,hit.code.getD "00000")

private def settings := verdict "relation_settings.catalog"
private def alter := verdict "relation_alter.catalog"
private def sequence := verdict "sequence.catalog"
private def index := verdict "index_environment"

#guard settings "ALTER TABLE elsewhere.public.t DISABLE RULE r" == some (.database,"0A000")
#guard settings "ALTER TABLE IF EXISTS elsewhere.public.t SET LOGGED" == some (.database,"0A000")
#guard settings "ALTER TABLE IF EXISTS postgres.pg_temp.t SET LOGGED" == some (.namespaceMissing,"00000")
#guard settings "ALTER TABLE IF EXISTS shadow.t SET LOGGED" == some (.namespaceMissing,"00000")
#guard settings "ALTER TABLE postgres.shadow.t SET LOGGED" == some (.namespaceMissing,"3F000")
#guard settings "ALTER TABLE postgres.public.t REPLICA IDENTITY FULL" == some (.relationMissing,"42P01")
#guard settings "ALTER TABLE postgres.public.pg_class DISABLE RULE r" == some (.relationMissing,"42P01")
#guard settings "ALTER TABLE IF EXISTS public.pg_class ENABLE ROW LEVEL SECURITY" == some (.relationMissing,"00000")
#guard settings "ALTER TABLE pg_class ENABLE ROW LEVEL SECURITY" == some (.protectedHeap,"42501")
#guard settings "ALTER TABLE pg_catalog.pg_class ENABLE ROW LEVEL SECURITY" == some (.protectedHeap,"42501")
#guard settings "ALTER TABLE IF EXISTS pg_class ENABLE ROW LEVEL SECURITY" == some (.protectedHeap,"42501")
#guard settings "ALTER TABLE pg_catalog.pg_class_oid_index ENABLE ROW LEVEL SECURITY" == some (.protectedIndex,"42501")
#guard (settings "ALTER TABLE pg_temp_3.t SET LOGGED").isNone
#guard (settings "ALTER TABLE pg_toast.t SET LOGGED").isNone
#guard (settings "ALTER TABLE information_schema.tables SET LOGGED").isNone
#guard (settings "ALTER TABLE pg_roles ENABLE ROW LEVEL SECURITY").isNone

#guard alter "ALTER INDEX pg_type_oid_index SET (fillfactor=80)" == some (.protectedIndex,"42501")
#guard alter "ALTER INDEX pg_catalog.pg_class_oid_index SET (fillfactor=80)" == some (.protectedIndex,"42501")
#guard alter "ALTER INDEX pg_class SET (fillfactor=70)" == some (.protectedHeap,"42501")
#guard alter "ALTER TABLE pg_temp.t SET (fillfactor=80)" == some (.namespaceMissing,"3F000")
#guard alter "ALTER TABLE IF EXISTS shadow.vacant ALTER n DROP IDENTITY" == some (.namespaceMissing,"00000")
#guard alter "ALTER VIEW pg_class RESET (security_barrier)" == some (.protectedHeap,"42501")
#guard alter "ALTER VIEW IF EXISTS restricted.v RESET (security_barrier)" == some (.namespaceMissing,"00000")
#guard alter "ALTER FOREIGN TABLE IF EXISTS private.ft ADD COLUMN a int" == some (.namespaceMissing,"00000")
#guard alter "ALTER INDEX pg_roles SET (fillfactor=80)" == some (.viewKind,"42809")
#guard (alter "ALTER TABLE ALL IN TABLESPACE a SET TABLESPACE b").isNone
#guard (alter "ALTER VIEW pg_roles RESET (security_barrier)").isNone

#guard sequence "ALTER SEQUENCE IF EXISTS pg_class CYCLE" == some (.protectedHeap,"42501")
#guard sequence "ALTER SEQUENCE IF EXISTS pg_type_oid_index NO CYCLE" == some (.protectedIndex,"42501")
#guard sequence "ALTER SEQUENCE IF EXISTS pg_temp.s CYCLE" == some (.namespaceMissing,"00000")
#guard sequence "ALTER SEQUENCE IF EXISTS pg_roles CYCLE" == some (.viewKind,"42809")
#guard (sequence "CREATE SEQUENCE IF NOT EXISTS pg_class CYCLE").isNone
#guard index "CREATE INDEX ON pg_temp.src (a)" == some (.namespaceMissing,"3F000")
#guard index "CREATE INDEX IF NOT EXISTS i ON public.absent (a)" == some (.relationMissing,"42P01")
#guard index "CREATE INDEX ON pg_roles (oid)" == some (.viewKind,"42809")
#guard (index "CREATE INDEX CONCURRENTLY ON pg_temp.src (a)").isNone
#guard (settings "CREATE INDEX ON pg_temp.src (a)").isNone

end SQLean.Tests.RelationAnalysis
