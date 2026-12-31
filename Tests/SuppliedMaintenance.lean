import SQLean.SuppliedMaintenance

namespace SQLean.Tests.SuppliedMaintenance
open SQLean.SuppliedMaintenance
open Lean (Json toJson)

private def tables :=
  r#"[{"name":"src","columns":[{"name":"k","type":"integer"}]},
      {"name":"alt","schema":"public","exposeUnqualified":true,"columns":[{"name":"v","type":"text"}]}]"#
private def bare := "{\"tables\":" ++ tables ++ "}"
private def closed := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private inductive Observation where
  | unparsed | held | conditional (report : Json)
  deriving BEq

private def observe (schema sql : String) (session : MaintenanceContract.Phase := .idle) :
    Observation := Id.run do
  let .ok (.maintenance cmd) := Advanced.parse sql | return .unparsed
  let some c := check? schema cmd session | return .held
  return .conditional c.report

private def expected (name : String) (vacuum analyze : Bool) : Observation :=
  let obj := Json.mkObj [("kind","table"),("schema","public"),("name",toJson name)]
  let item := Json.mkObj [("relation",obj),("columns",Json.arr #[])]
  let yes := Json.mkObj [("analyze",toJson analyze),("maintenanceWork",Json.arr #[item]),
    ("skippedMaintenance",Json.arr #[])]
  let no := Json.mkObj [("analyze",toJson analyze),("maintenanceWork",Json.arr #[]),
    ("skippedMaintenance",Json.arr #[obj]),("warning","01000")]
  .conditional (Json.mkObj [("vacuum",toJson vacuum),("ifEligible",yes),("otherwise",no)])

#guard observe bare "ANALYZE src" == expected "src" false true
#guard observe bare "VACUUM src" == expected "src" true false
#guard observe closed "VACUUM ANALYZE src" == expected "src" true true
#guard observe closed "VACUUM (ANALYZE) public.src" == expected "src" true true
#guard observe bare "ANALYZE public.alt" == expected "alt" false true
#guard (parsePostgreSQL? closed "VACUUM ANALYZE src;").isSome

-- Target resolution is mandatory even when the eventual role would skip it.
#guard observe closed "VACUUM missing" == .held
#guard observe bare "ANALYZE other.src" == .held
#guard observe bare "ANALYZE postgres.public.src" == .held
#guard observe bare "VACUUM" == .held
#guard observe bare "VACUUM ANALYZE src(k)" == .held
#guard observe bare "ANALYZE src(z)" == .held
#guard observe closed "VACUUM ANALYZE src,src" == .held
#guard observe closed "VACUUM (ANALYZE ON) src" == .held
#guard observe bare "VACUUM (FREEZE, ANALYZE) src" == .held
#guard observe bare "VACUUM src" .active == .held
#guard observe bare "ANALYZE src" .active == .held
#guard observe bare "ANALYZE src" .failed == .held
#guard observe (bare.replace "\"src\"" "\"pg_class\"") "ANALYZE pg_class" == .held
#guard observe (bare.replace "\"exposeUnqualified\":true" "\"exposeUnqualified\":false") "VACUUM alt" == .held
#guard observe (bare.replace "\"tables\":" r#""privilegeState":{},"tables":"#) "VACUUM src" == .held
#guard observe (bare.replace "\"tables\":" r#""maintenanceAccess":{},"tables":"#) "VACUUM src" == .held
#guard observe (bare.replace "\"tables\":" r#""rawModeVariables":[],"tables":"#) "VACUUM src" == .held
#guard observe (bare.replace "\"k\"" r#""k","unknown":true"#) "VACUUM src" == .held
#guard observe (closed.replace "[]" r#"["CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1'"]"#)
  "VACUUM src" == .held

-- Any agreeing explicit role inventory selects exactly the corresponding
-- branch. No concrete role, ACL, relation OID or page count is needed.
example (c : Certificate schema cmd session) (h : Compatible c s a obj)
    (rich : MaintenanceContract.Targets.Certificate s a session cmd) :
    rich.plan = c.plan (MaintenanceContract.Targets.eligible s a obj) :=
  c.agrees h rich

end SQLean.Tests.SuppliedMaintenance
