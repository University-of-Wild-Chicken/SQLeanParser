import SQLean.SuppliedIndexDefinition

namespace SQLean.Tests.SuppliedIndexDefinition

private def tables :=
  r#"[{"name":"src","columns":[{"name":"a","type":"integer"},{"name":"b","type":"int4"},{"name":"s","type":"name"}]},
      {"name":"other_table","schema":"public","exposeUnqualified":true,"columns":[{"name":"k","type":"int"}]}]"#
private def bare := "{\"tables\":" ++ tables ++ "}"
private def closed := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private inductive Observation where
  | unparsed | held | created (entry : IndexDefinitionContract.Entry) (guarded : Bool)
  deriving BEq

private def observe (schema sql : String) : Observation := Id.run do
  let .ok stmt := Advanced.parse sql | return .unparsed
  let some c := SQLean.SuppliedIndexDefinition.check? schema stmt | return .held
  return .created c.entry c.command.ifNotExists

private def a : IndexDefinitionContract.Key := ⟨1,"int4_ops",none,0,[]⟩
private def b : IndexDefinitionContract.Key := ⟨2,"int4_ops",none,0,[]⟩
private def s : IndexDefinitionContract.Key := ⟨3,"name_ops",some "C",0,[]⟩
private def tree (ks : List IndexDefinitionContract.Key) (partialIndex := false)
    (guarded := false) : Observation :=
  .created ⟨"public","ix","src","btree",false,false,ks,[],[],none,partialIndex⟩ guarded

private def basic := "CREATE INDEX ix ON src USING btree(a int4_ops)"
private def hashed := "CREATE INDEX ix ON src USING hash(s name_ops) WITH (fillfactor = 10)"

#guard observe bare basic == tree [a]
#guard observe closed "CREATE INDEX IF NOT EXISTS ix ON src USING btree(a int4_ops)" == tree [a] false true
#guard observe bare "CREATE INDEX IF NOT EXISTS ix ON src (b)" == tree [b] false true
#guard observe closed "CREATE INDEX ix ON public.src (b,a)" == tree [b,a]
#guard observe bare "CREATE INDEX ix ON src (a) WHERE a < 20 OR a > 980" == tree [a] true
#guard observe closed "CREATE INDEX ix ON src (b int4_ops) WHERE s < 'B'" == tree [b] true
#guard observe bare "CREATE INDEX ix ON src (s name_ops) WHERE src.s >= 'J' AND src.s < 'K'" == tree [s] true
#guard observe closed hashed ==
  .created ⟨"public","ix","src","hash",false,false,[s],[],["fillfactor=10"],none,false⟩ false
#guard (SQLean.SuppliedIndexDefinition.parsePostgreSQL? bare hashed).isSome

private def collated := r#"{"tables":[{"name":"src","columns":[{"name":"s","type":"name"}],
  "columnCollations":[{"column":"s","collation":"POSIX"}]}]}"#
#guard observe collated "CREATE INDEX ix ON src(s) WHERE s >= 'A'" ==
  tree [⟨1,"name_ops",some "POSIX",0,[]⟩] true

-- No collision, privilege or lookup failure is decided by the compact rule.
#guard observe bare "CREATE INDEX IF NOT EXISTS other_table ON src (a)" == .held
#guard observe bare "CREATE INDEX ON src (a)" == .held
#guard observe bare "CREATE UNIQUE INDEX ix ON src(a)" == .held
#guard observe closed "CREATE INDEX CONCURRENTLY ix ON src(a)" == .held
#guard observe closed "CREATE INDEX ix ON src(a public.int4_ops)" == .held
#guard observe bare "CREATE INDEX ix ON src(b name_ops)" == .held
#guard observe bare "CREATE INDEX ix ON src(a) INCLUDE (b)" == .held
#guard observe bare "CREATE INDEX ix ON src((a + 1))" == .held
#guard observe bare "CREATE INDEX ix ON src(a) WHERE a < b" == .held
#guard observe bare "CREATE INDEX ix ON src(a) TABLESPACE pg_default" == .held
#guard observe bare (hashed.replace "10" "9") == .held
#guard observe bare (hashed.replace "10" "75.0") == .held
#guard observe (bare.replace "\"src\"" "\"pg_class_oid_index\"") (basic.replace "src" "pg_class_oid_index") == .held
#guard observe (bare.replace "\"tables\":" r#""indexState":{"indexes":[],"otherRelations":[]},"tables":"#) basic == .held
#guard observe (bare.replace "\"tables\":" r#""indexLayout":{},"tables":"#) hashed == .held
#guard observe (bare.replace "\"a\"" r#""a","unknown":true"#) basic == .held
#guard observe (closed.replace "\"public\"" "\"private_ns\"") basic == .held
#guard observe (closed.replace "[]" r#"["CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1'"]"#)
  basic == .held

end SQLean.Tests.SuppliedIndexDefinition
