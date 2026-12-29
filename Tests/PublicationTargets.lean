import SQLean.AdvancedParser
import SQLean.ReplicationContract.PublicationTargets

namespace SQLean.Tests.PublicationTargets
open Advanced ReplicationContract ReplicationContract.PublicationTargets

-- Earlier schema checks, filters, membership order and other tables
-- cannot turn a missing relation into a successful membership change.
example (member : .table t cols pred ∈ xs)
    (missing : ClosedAlter.Absent tables InitialCatalog.relationNames t.name)
    (complete : Covers tables s t) :
    ¬ Nonempty (Certificate (some s) (.publicationMembers name action xs)) :=
  excludes member missing complete

example (missing : ClosedAlter.Absent tables InitialCatalog.relationNames t.name)
    (complete : Covers tables s t) :
    ¬ Nonempty (Certificate (some s)
      (.publicationCreate name false [.schema none,.table t cols pred] options)) :=
  excludes (cols := cols) (pred := pred) (by simp [objects]) missing complete

private def inspect (sql : String) (env : String := "{\"tables\":[]}") : Option String := do
  let .ok (.replicationDDL c) := Advanced.parse sql | none
  return (← missing? env c).target.name

#guard inspect "CREATE PUBLICATION p FOR TABLE ONLY public.t (a) WHERE (a > 0)" == some "t"
#guard inspect "CREATE PUBLICATION p FOR TABLES IN SCHEMA public, TABLE missing" == some "missing"
#guard inspect "ALTER PUBLICATION p DROP TABLE t" == some "t"
#guard inspect "ALTER PUBLICATION p SET TABLES IN SCHEMA s, TABLE t" == some "t"
#guard inspect "ALTER PUBLICATION p ADD TABLE postgres.public.t" == some "t"
#guard inspect "ALTER PUBLICATION p ADD TABLE pg_publication, t" == some "t"
#guard inspect "CREATE PUBLICATION p FOR ALL TABLES" == none
#guard inspect "CREATE PUBLICATION p FOR TABLES IN SCHEMA s, t" == none
#guard inspect "ALTER PUBLICATION p ADD TABLE pg_catalog.pg_publication" == none
#guard inspect "ALTER PUBLICATION p DROP TABLE t" "{\"tables\":[],\"other\":true}" == none
#guard inspect "ALTER SUBSCRIPTION s ADD PUBLICATION p" == none

end SQLean.Tests.PublicationTargets
