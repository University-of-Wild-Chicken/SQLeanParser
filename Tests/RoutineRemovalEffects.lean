import SQLean.CallContract.RemovalJson

namespace SQLean.Tests.RoutineRemovalEffects
open Advanced CallContract CallContract.Removal

private def one : DropRoutine := ⟨.function,none,"fresh_binding",[⟨.int,[]⟩],false,false⟩
private def zero := {one with types := []}
private def make (arg : TypeName) : Routine :=
  {name := one.name, schema := some "public", arguments := [⟨none,⟨arg,[]⟩,.input⟩],
   result := .scalar ⟨.int,[]⟩, body := .directReturn 1}
private def start : Registry := ⟨["public"],[make .text,make .int,make .bigInt],some ⟨true,true⟩⟩

#guard (check? .basicV37 [] one).isSome
#guard (check? .basicV37 [] {zero with kind := .procedure}).isSome
#guard (check? .basicV37 [] {zero with name := "sum"}).isNone
#guard (check? .basicV37 [] {one with types := [⟨.named none "user_type",[]⟩]}).isNone
#guard (choose start one).join == some (make .int)
#guard (choose start zero).isNone
#guard (choose start {zero with ifExists := true}) == some none
#guard (choose start {one with kind := .procedure, ifExists := true}).isNone
#guard (choose {start with dropConditions := none} one).isNone
#guard (choose {start with dropConditions := some ⟨false,true⟩} one).isNone
#guard (choose {start with dropConditions := some ⟨true,false⟩} {one with cascade := true}).isNone
#guard (successor start (some (make .int))).definitions == [make .text,make .bigInt]
#guard (successor start none).definitions == start.definitions

end SQLean.Tests.RoutineRemovalEffects
