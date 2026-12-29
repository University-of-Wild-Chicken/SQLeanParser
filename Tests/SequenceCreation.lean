import SQLean.StatementContract
import SQLean.SequenceContract.Prerequisites

namespace SQLean.Tests.SequenceCreation
open Advanced SequenceContract

private def demo : SequenceDDL :=
  ⟨true,false,⟨none,"ticket"⟩,[.asType .smallint,.increment (-2),.start (-3),
    .restart (some (-7)),.cache 4,.cycle true],.permanent⟩

private def conditional (ctx : StatementContract.Context) (cmd : SequenceDDL) : Bool :=
  match StatementContract.check ctx (.sequenceDDL cmd) with
  | .ok (.conditional ..) => true
  | _ => false

#guard conditional {} demo
#guard conditional {} {demo with conditional := true}
#guard conditional {} {demo with persistence := .temporary}
#guard conditional {} {demo with persistence := .unlogged}
#guard conditional {} {demo with options := [.owned none]}
#guard !(conditional {} {demo with options := [.cache 0]})
#guard !(conditional {} {demo with options := [.increment 1,.increment 2]})
#guard !(conditional {} {demo with options := [.owned (some ⟨⟨none,"t"⟩,"c"⟩)]})
#guard !(conditional {} {demo with create := false})
#guard !(conditional {} {demo with options := [.asNamed ["int4"]]})
#guard !(conditional {} {demo with target := ⟨some "public","ticket"⟩, persistence := .temporary})
#guard Creation.storage {demo with target := ⟨some "pg_temp","ticket"⟩} == .temporary
#guard parameters none demo.options == ⟨.smallint,-2,-32768,-1,-3,-7,false,4,true⟩

example : Prerequisites.defect {demo with options := [.asNamed ["other"]]} =
    some .sequenceType := by decide
example : Prerequisites.defect {demo with conditional := true, options := [.asNamed ["other"]]} =
    none := by decide
example : Prerequisites.defect {demo with options := [.asNamed ["int4"]]} = none := by decide

example (plan : Creation.Plan demo) (step : TransitionWith grants s tabs actor demo out) :
    Creation.Effect demo grants s tabs actor out :=
  (plan.transition_iff).mp step

end SQLean.Tests.SequenceCreation
