import SQLean.PLpgSQL.TransitionPlan

namespace SQLean.Tests.PLTransitionPlan
open PLpgSQL.TransitionPlan
private def site : Site := ⟨"public","t","update","after",false,some "o",some "n"⟩
private def insertSite : Site := {site with operation := "insert", oldTable := none}
private def fromOne := "EXPLAIN (TIMING off, COSTS off, VERBOSE on) SELECT * FROM n"
private def fromBoth := "EXPLAIN (TIMING off, COSTS off, VERBOSE on) SELECT * FROM o a FULL JOIN n b USING (id)"
private def joined := Input.both "o" "n" "a" "b" "id"
private def plan : Plan := ⟨joined,"total","line",fromBoth⟩

#guard parsed? fromOne == some (.one "n")
#guard parsed? fromBoth == some joined
#guard (parsed? (fromBoth.replace "FULL" "LEFT")).isNone
#guard (parsed? (fromBoth.replace "n b" "n a")).isNone
#guard (parsed? (fromBoth.replace "VERBOSE on" "ANALYZE on")).isNone
#guard (parsed? (fromBoth ++ " WHERE true")).isNone
#guard (parsed? (fromBoth ++ "; SELECT 1")).isNone
#guard (parsed? (fromOne.replace "FROM n" "FROM pg_class")).isNone
#guard (plan? (plan.loop true)).isSome
#guard (plan? (plan.loop false)).isNone
#guard (plan? ({plan with line := "tg_op"}.loop true)).isNone
#guard (plan? ({plan with line := "total"}.loop true)).isNone
#guard missing site joined == []
#guard missing insertSite joined == ["o"]
#guard problem? site joined ["id"] == none
#guard problem? site joined ["other"] == some (.key "id")
#guard problem? insertSite joined ["other"] == some (.absent "o")
#guard problem? {site with oldTable := none, newTable := none} joined [] == some (.absent "o")
#guard problem? {site with newTable := none} joined [] == some (.absent "n")
#guard bits insertSite == 4 && bits site == 16 && bits {site with operation := "delete"} == 8
#guard collect "prefix " [] == "prefix "
#guard collect "" ["Full Join", "  -> scan", "  -> scan"] == "Full Join\n  -> scan\n  -> scan\n"
#guard collect "" ["λ", ""] == "λ\n\n"

end SQLean.Tests.PLTransitionPlan
