import SQLean.IndexContract.Lookup
import SQLean.AdvancedParser
import SQLean.SchemaJson

namespace SQLean.Tests.ColumnIndexLookup
open Advanced IndexContract.Lookup

private def facts : Facts := ⟨["btree","hash","brin","gist","gin","spgist"],true,true,true,[]⟩

private def names : StoredTransform.Names :=
  ⟨"db",["public","pg_catalog"],["public","pg_catalog"],["t","x"],[],["t"],["t"],[],[]⟩

private def result (text : String) (f : Facts := facts) (tx : Bool := false)
    (ns : StoredTransform.Names := names) (fuel : Nat := 1024) : String := Id.run do
  let .ok (.createIndex cmd) := Advanced.parse text | return "parse"
  let .ok tabs := decodeCatalogJson
    "{\"tables\":[{\"schema\":\"public\",\"exposeUnqualified\":true,\"name\":\"t\",\"columns\":[{\"name\":\"a\",\"type\":\"int\"},{\"name\":\"j\",\"type\":\"json\"}]}]}"
    | return "schema"
  match check .basicV37 tabs ⟨[],[]⟩ ns f tx cmd fuel with
  | .ok cert => return if cert.definition.created then cert.definition.requested.name else "skip"
  | .error (.invalid d) | .error (.unsupported d) => return d.code
  | .error (.inconclusive _) => return "fuel"

#guard compact "{\"tables\":[],\"rawModeVariables\":[]}"
#guard !compact "{\"tables\":[],\"indexState\":{}}"
#guard result "CREATE INDEX ON t(a)" == "t_a_idx"
#guard result "CREATE INDEX ON t(a,a) INCLUDE (a)" == "t_a_a1_a2_idx"
#guard result "CREATE INDEX t ON t(a)" == "postgresql.42P07"
#guard result "CREATE INDEX IF NOT EXISTS t ON t(a)" == "skip"
#guard result "CREATE INDEX IF NOT EXISTS t ON t(q)" == "postgresql.42703"
#guard result "CREATE INDEX IF NOT EXISTS t ON t(j)" == "postgresql.42704"
#guard result "CREATE INDEX IF NOT EXISTS t ON x(q)" == "postgresql.42P01"
#guard result "CREATE INDEX ON q(q)" == "index_lookup"
#guard result "CREATE INDEX ON t USING x(q)" == "postgresql.42704"
#guard result "CREATE INDEX ON t USING hash(a)" == "index_lookup"
#guard result "CREATE INDEX ON t(a COLLATE x)" == "postgresql.42704"
#guard result "CREATE INDEX ON t(a COLLATE x.y)" == "postgresql.3F000"
#guard result "CREATE INDEX ON t(a COLLATE \"C\")" == "postgresql.42804"
#guard result "CREATE INDEX ON t(a x)" == "postgresql.42704"
#guard result "CREATE INDEX ON t(a q)" == "index_lookup"
#guard result "CREATE INDEX ON t(a) INCLUDE (q)" == "postgresql.42703"
#guard result "CREATE INDEX CONCURRENTLY ON t(a)" == "t_a_idx"
#guard result "CREATE INDEX CONCURRENTLY ON t(a)" facts true == "index_lookup"
#guard result "CREATE INDEX CONCURRENTLY ON t(a)" {facts with allowConcurrent := false} == "index_lookup"
#guard result "CREATE INDEX ON t(a)" {facts with authorized := false} == "index_lookup"
#guard result "CREATE INDEX ON t(a)" {facts with methods := ["btree"]} == "environment.indexLookup"
#guard result "CREATE INDEX ON t(a)" facts false {names with relations := []} == "environment.indexLookup"
#guard result "CREATE INDEX ON t(a)" facts false names 0 == "fuel"

private def extra : Facts :=
  {facts with methods := facts.methods ++ ["ixhash"]
              intClasses := [⟨"public","ixclass","ixhash","hashhandler",true,true⟩,
                             ⟨"public","x","btree","bthandler",true,false⟩]}

private def extended := {names with btreeClasses := [("public","x")]}

#guard result "CREATE INDEX ON t USING ixhash(a)" extra false extended == "t_a_idx"
#guard result "CREATE INDEX IF NOT EXISTS t ON t USING ixhash(a)" extra false extended == "skip"
#guard result "CREATE INDEX ON t USING ixhash(a DESC)" extra false extended == "index_lookup"
#guard result "CREATE INDEX ON t USING ixhash(j)" extra false extended == "index_lookup"
#guard result "CREATE INDEX ON t(a x)" extra false extended == "t_a_idx"
#guard result "CREATE INDEX ON t(a x)" extra == "environment.indexLookup"

end SQLean.Tests.ColumnIndexLookup
