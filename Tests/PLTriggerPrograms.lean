import SQLean.PLpgSQL.TriggerPrograms
import SQLean.PLpgSQL.TriggerAnchor

namespace SQLean.Tests.PLTriggerPrograms
open PLpgSQL Advanced

private def trigger (b : PLProgram) : Routine :=
  {name := "test_fire",schema := none,arguments := [],result := .scalar ⟨.named none "trigger",[]⟩,
    body := .plpgsql b}

section
open TriggerDDL
private def pk : Plan := ⟨true,"items","i"⟩
private def ix : Plan := ⟨false,"items","j"⟩

#guard (certify (trigger pk.body)).isSome
#guard (certify (trigger ix.body)).isSome
#guard (certify (trigger (.sqlStatement pk.command .done))).isNone
#guard (certify (trigger (.sqlStatement ix.command (.returnValue .null .done)))).isNone
#guard (certify (trigger ({pk with table := "pg_class"} : Plan).body)).isNone
#guard pk.indexName == "items_pkey" && ix.indexName == "items_j_idx"
#guard error pk .active == some "55006"
#guard error ix .missing == some "42P01"
#guard error pk .noColumn == some "42703"
#guard error pk (.idle [none,some 1,some 1]) == some "23505"
#guard error pk (.idle [none,none]) == some "23502"
#guard error pk (.idle [some 1,some 2]) == none
#guard error ix (.idle [none,some 1,some 1]) == none
end

section
open TriggerSlot
private def plan : Plan := ⟨"slot","hubs","sname","anchor","parent"⟩
private def input : Input := ⟨true,[⟨"alpha",some 2⟩,⟨"beta",some 3⟩],some "alpha",some 2,none⟩

#guard (certify (trigger plan.body)).isSome
#guard (certify (trigger ({plan with target := "new"} : Plan).body)).isNone
#guard valid input
#guard !valid {input with hubs := ⟨"alpha ",some 1⟩::input.hubs}
#guard !valid {input with slotno := some 2147483648}
#guard evaluate input == .assigned (some "HS.alpha.2")
#guard evaluate {input with oldHub := some "beta"} == .moved
#guard evaluate {input with oldHub := some "alpha  "} == .assigned (some "HS.alpha.2")
#guard evaluate {input with oldHub := some "removed"} == .assigned (some "HS.alpha.2")
#guard evaluate {input with oldHub := some "beta",slotno := some 3} == .bounds
#guard evaluate {input with hubname := some "missing",slotno := some 0} == .missing
#guard evaluate {input with hubname := none} == .missing
#guard evaluate {input with slotno := none} == .assigned none
#guard evaluate {input with slotno := some 0} == .bounds
#guard evaluatedName "abc12345678901" (some 99) == .assigned (some "HS.abc12345678901.99")
#guard evaluatedName "abc12345678901" (some 100) == .long "HS.abc12345678901.100"
#guard TriggerAnchor.Binding.absent.issue.isSome
#guard (TriggerAnchor.Binding.resolved 17400).issue.isNone
end

section
open TriggerProgress
private def observation : Observation := ⟨100,17000,"COPY FROM","PIPE",100,0,2,1⟩
private def progress : Progress := ⟨true,100,some observation⟩

#guard visible progress 17000
#guard !visible progress 17001
#guard !visible {progress with backendPid := 101} 17000
#guard !visible {progress with row := some {observation with bytesTotal := 10}} 17000
#guard visible {progress with row := some {observation with type := "FILE",bytesTotal := 100}} 17000
#guard value "probe" none == .null
#guard value "probe" (some observation) != .null
end

#guard (TriggerRecord.certify (trigger (TriggerRecord.body "relay"))).isSome
#guard (TriggerRecord.certify (trigger (TriggerRecord.body "test_fire"))).isNone
#guard (TriggerRecord.certify (trigger (TriggerRecord.body "length"))).isNone
#guard TriggerRecord.identity "copy_arg" "one" != TriggerRecord.identity "copy_arg" "two"

end SQLean.Tests.PLTriggerPrograms
