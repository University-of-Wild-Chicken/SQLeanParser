import SQLean.PLpgSQL.IsolationToast

namespace SQLean.Tests.IsolationToast
open PLpgSQL.IsolationToast

private def source := "DO $$ DECLARE snapshot payload; BEGIN " ++
  "SELECT * INTO snapshot FROM queue_rows; DELETE FROM queue_rows; COMMIT; " ++
  "PERFORM pg_advisory_lock(73); RAISE NOTICE 'size = %', length(snapshot::text); END $$"

private def accepts (sql : String) : Bool := Id.run do
  let .ok (.doBlock p) := Advanced.parse sql | return false
  let some c := check? sql p | return false
  return c.site.relation == "queue_rows" && c.site.composite == "payload" &&
    c.site.localName == "snapshot" && c.site.key == 73 && c.issue.isNone

#guard accepts source
#guard accepts (source.replace "pg_advisory_lock" "pg_catalog.pg_advisory_lock")
#guard !accepts (source.replace "snapshot::text" "snapshot.b::text")
#guard !accepts (source.replace "payload" "pg_class")
#guard !accepts (source.replace "size = %" "size = %%")
#guard !accepts (source.replace "DELETE FROM queue_rows" "DELETE FROM other_rows")
#guard !accepts (source.replace "COMMIT" "ROLLBACK")
#guard !accepts (source.replace "lock(73)" "lock(73,1)")
#guard !accepts (source.replace "PERFORM" "PERFORM 1; PERFORM")
#guard !accepts (source.replace "INTO snapshot" "INTO missing")
#guard !accepts (source.replace "length" "abs")

private def mixed : Bool := Id.run do
  let .ok (.doBlock p) := Advanced.parse source | return false
  return (check? (source.replace "73" "32") p).isNone

#guard mixed

end SQLean.Tests.IsolationToast
