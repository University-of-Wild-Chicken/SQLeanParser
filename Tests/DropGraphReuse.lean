import SQLean.ObjectDropContract.GraphReuse

namespace SQLean.Tests.DropGraphReuse
open Advanced ObjectDropContract ObjectDropContract.GraphReuse

private def owner : ObjectOwnerContract.State :=
  ⟨"db","admin","admin",[⟨"admin",true,true,true,true,[],[]⟩],
    ["pg_catalog","public"],["public","pg_catalog"],[],
    some [("pg_class","t"),("pg_proc","f")]⟩

private def graph : Graph :=
  {names := ⟨owner,[],[],[]⟩, columns := [], temporarySchema := none, additional := [],
    dependencies := [], closed := [], pinned := []}

private def input : State :=
  {graph, closedNames := [("pg_proc","f"),("pg_class","t")], inTransactionBlock := some true}

private def dropT := singleTable "t" true false

#guard ready graph
#guard (fromRoutine? graph dropT).isSome
#guard (fromRoutine? graph ⟨.relations .index true [["t"]],true,false⟩).isNone
#guard (fromRoutine? graph ⟨.named .collation [["t"]],true,false⟩).isSome
#guard !ready {graph with temporarySchema := some "pg_temp_2"}
#guard !ready {graph with names := {graph.names with owners := {owner with closedNames? := none}}}
#guard (fromObject? input).isSome
#guard (fromObject? {input with closedNames := [("pg_proc","f")]}).isNone

example (x : ForObjects g c) (s : State) (graph : s.graph = g)
    (keys : s.closedNames = x.keys) (bad : transition x.input c = .error (.sql code)) :
    ¬ Nonempty (Certificate (some s) c) := x.excludes s graph keys bad

example (x : ForObjects g c) (s : State) (graph : s.graph = g)
    (keys : s.closedNames = x.keys) (ok : transition s c = .ok o) :
    transition x.input c = .ok (graphOutput o) := by
  rw [x.agrees s graph keys,ok]
  rfl

end SQLean.Tests.DropGraphReuse
