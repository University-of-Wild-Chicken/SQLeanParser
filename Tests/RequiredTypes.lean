import SQLean.NominalContract.CastLookup
import SQLean.AdvancedParser

namespace SQLean.Tests.RequiredTypes
open Advanced NominalContract.CastLookup

private def closed := r#"{"tables":[],"typeCatalog":{"searchPath":["pg_catalog","public"],"closedNamespaces":["pg_catalog","public"],"enums":[],"relations":[]}}"#
private def partialPath := closed.replace "\"closedNamespaces\":[\"pg_catalog\"," "\"closedNamespaces\":["
private def supplied := closed.replace "\"relations\":[]" "\"relations\":[{\"schema\":\"public\",\"name\":\"cell\"}]"

private def missing (sql : String) (env := closed) : Option (List String) := do
  let .query q ← (Advanced.parse sql).toOption | none
  let r ← check? env q
  return r.missing.namespaceName.toList ++ [r.missing.name]

#guard missing "SELECT 'x'::cell" == some ["cell"]
#guard missing "SELECT 'x'::cell[]" == some ["cell"]
#guard missing "SELECT 'x'::public.cell" partialPath == some ["public","cell"]
#guard missing "SELECT 'x'::cell" partialPath == none
#guard missing "SELECT 'x'::cell" supplied == none
#guard missing "SELECT ('x'::cell) <@ 'y'" == some ["cell"]
#guard missing "SELECT 'x'::cell ~ 'y'" == some ["cell"]
#guard missing "SELECT 'x'::cell OPERATOR(public.===) 3" == some ["cell"]
#guard missing "SELECT 'x'::cell IS JSON" == some ["cell"]
#guard missing "SELECT CASE WHEN false THEN 'x'::cell END" == some ["cell"]
#guard missing "SELECT * FROM unlisted(3,'x'::cell)" == some ["cell"]
#guard missing "SELECT 1 WHERE false AND null::cell IS NULL" == some ["cell"]
#guard missing "WITH cell AS (SELECT 1) SELECT null::cell" == some ["cell"]
#guard missing "WITH unused AS (VALUES (1::cell)) SELECT 0" == some ["cell"]
#guard missing "SELECT null::xml" == none
#guard missing "SELECT null::pg_class" == none
#guard missing "SELECT null::_cell" == none
#guard missing "SELECT null::app.cell" == none
#guard missing "SELECT null::pg_temp.cell" == none
#guard missing "SELECT null::cell" "{\"tables\":[]}" == none
#guard missing ("SELECT null::" ++ String.ofList (List.replicate 64 'x')) == none

theorem noProjection (r : Refutation src q) (cert : NominalContract.Certificate r.snapshot ps q) : False :=
  NominalContract.RequiredTypes.noCertificate r.missing.required r.missing.absent (by decide) cert

end SQLean.Tests.RequiredTypes
