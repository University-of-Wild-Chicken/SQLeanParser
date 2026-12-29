import SQLean.QueryClauseExclusions

namespace SQLean.Tests.QueryClauseExclusions
open Advanced SQLean.QueryClauseExclusions

private def body : Advanced.Query := {body := .select {items := []}}
private def defn : Advanced.CTE :=
  {name := "q",query := body,options := {cycle := some ⟨["k"],"mark",none,"path"⟩}}
private def stmt : Advanced.Query := {body with ctes := [defn]}

example : ¬ SelectContract.SelectValid profile cat env stmt columns := cycle_excludes (.head rfl)

#guard (cycle? stmt).isSome
#guard (cycle? {stmt with recursive := true}).isNone
#guard (cycle? body).isNone
#guard (inspect? "{\"tables\":[]}" stmt "cycle_mark").isSome
#guard (inspect? "{\"tables\":[]}" stmt "postgresql.42704").isNone
#guard (inspect? "{\"tables\":[]}" {body := .select {items := [],having := some .setToDefault}} "having").isSome
#guard (inspect? "{\"tables\":[]}" body "group_by").isNone

end SQLean.Tests.QueryClauseExclusions
