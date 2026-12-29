import SQLean.AdvancedParser
import SQLean.ReplicationContract.Prerequisites

namespace SQLean.Tests.ReplicationDeclarations
open Advanced ReplicationContract Prerequisites Declaration

example (cert : Certificate s (.subscriptionCreate n c pubs os))
    (disconnected : (startup os).connect = false) :
    (startup os).enabled = false ∧ (startup os).createSlot = false ∧
    (startup os).copyData = false :=
  Startup.offline (compatible (transition_requires cert.step)) disconnected

example (slotless : (startup os).noSlot = true) (linked : (startup os).createSlot = true) :
    ¬ Nonempty (Certificate s (.subscriptionCreate n c pubs os)) := by
  rintro ⟨cert⟩
  have noSlot := Startup.slotless (compatible (transition_requires cert.step)) slotless
  simp [linked] at noSlot

example (schema : .schema ns ∈ xs) (table : .table t (c :: cs) p ∈ xs) :
    ¬ Nonempty (Certificate s (.publicationMembers n a xs)) := by
  rintro ⟨cert⟩
  exact schemaColumns (a := a) schema table (transition_requires cert.step)

private def verdict (sql : String) : String := Id.run do
  let .ok (.replicationDDL cmd) := Advanced.parse sql | return "parse"
  return ((exclude? cmd).map (tag ·.why)).getD "open"

#guard verdict "CREATE PUBLICATION p WITH (publish='update,truncate')" == "open"
#guard verdict "CREATE PUBLICATION p WITH (publish='update\u000c,truncate')" == "open"
#guard verdict "CREATE PUBLICATION p WITH (publish='update,commit')" == "publish"
#guard verdict "CREATE PUBLICATION p FOR TABLE t, t" == "open"
#guard verdict "CREATE PUBLICATION p FOR TABLE t(a), t" == "objects"
#guard verdict "CREATE PUBLICATION p FOR TABLE t(a), s.t" == "open"
#guard verdict "ALTER PUBLICATION p DROP TABLE t WHERE (x)" == "objects"
#guard verdict "ALTER PUBLICATION p ADD TABLE t WHERE (x IN (SELECT 1))" == "row_filter"
#guard verdict "ALTER PUBLICATION p ADD TABLE t WHERE (a < random())" == "row_filter"
#guard verdict "ALTER PUBLICATION p ADD TABLE t WHERE (length(a) > 4)" == "open"
#guard verdict "ALTER SUBSCRIPTION s SET (binary=1)" == "open"
#guard verdict "ALTER SUBSCRIPTION s SET (binary=0x1)" == "open"
#guard verdict "ALTER SUBSCRIPTION s SET (binary=0x2)" == "settings"
#guard verdict "ALTER SUBSCRIPTION s SET (binary=0b0_1)" == "open"
#guard verdict "ALTER SUBSCRIPTION s SET (binary='1')" == "settings"
#guard verdict "ALTER SUBSCRIPTION s ADD PUBLICATION a,a WITH (refresh=false)" == "publications"
#guard verdict "ALTER SUBSCRIPTION s SKIP (lsn='0/0')" == "skip"
#guard verdict "ALTER SUBSCRIPTION s SKIP (lsn=NONE)" == "open"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'dbname=x' PUBLICATION p WITH (connect=false, enabled)" == "startup"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'dbname=x' PUBLICATION p WITH (connect=false, slot_name=NONE)" == "open"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'dbname=x' PUBLICATION p WITH (slot_name=NONE, create_slot=false)" == "startup"
#guard verdict "CREATE SUBSCRIPTION s CONNECTION 'dbname=x' PUBLICATION p WITH (slot_name=NONE, create_slot=false, enabled=false)" == "open"

end SQLean.Tests.ReplicationDeclarations
