import SQLean.RoutinePropertyContract.Projection
import SQLean.AdvancedParser

namespace SQLean.Tests.RoutinePropertyProjection
open Advanced RoutinePropertyContract

private def objects : AlterObjectContract.State := ⟨"db","actor",false,["actor"],["a"],["a"],["a"],["a"],[],
  [⟨.function,30000,"a","s","actor",none,[]⟩],[]⟩
private def row : Attributes :=
  ⟨30000,true,"volatile",false,false,false,"unsafe",100,1000,none,none,[("enable_indexscan","on")]⟩

private def edit (sql : String) : Option Attributes := do
  let .ok (.routineProperties cmd) := Advanced.parse ("ALTER FUNCTION s " ++ sql) | none
  let p ← (project objects cmd).toOption
  return p.plan.writes.foldl Write.apply row

#guard edit "STRICT IMMUTABLE COST 1.25 PARALLEL SAFE" ==
  some {row with strict := true, volatility := "immutable", cost := .finite (5 * 2^147), parallelSafety := "safe"}
#guard edit "SET enable_indexscan TO off SET work_mem TO '2MB'" ==
  some {row with config := [("enable_indexscan","off"),("work_mem","2MB")]}
#guard edit "RESET enable_indexscan SET enable_indexscan TO off RESET ALL" == some {row with config := []}
#guard (edit "STRICT ROWS 5").isNone
#guard (edit "STRICT SUPPORT missing").isNone
#guard (edit "LEAKPROOF").isNone
#guard (edit "SET work_mem FROM CURRENT").isNone
#guard (edit "SET TIME ZONE 'neverzone'").isNone
#guard knownZone "Europe/London" && knownZone "abc_3"

example (p : Projected obj cmd) (ok : legal obj facts = true)
    (entry : facts.attributes.find? (·.oid == p.identity.target.oid) = some attr) :
    Nonempty (Certificate (some obj) (some facts) cmd) :=
  ⟨p.complete facts attr ok entry⟩

end SQLean.Tests.RoutinePropertyProjection
