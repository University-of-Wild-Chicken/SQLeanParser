import SQLean.PLpgSQL.BackendPolling
import SQLean.PLpgSQL.HandledField
import SQLean.PLpgSQL.CalleeSites
import SQLean.PLpgSQL.ConversionRetry
import SQLean.PLpgSQL.QueryTypeLimit
import SQLean.PLpgSQL.StackedCall
import SQLean.PLpgSQL.TypeResolution

namespace SQLean.Tests.PLCallContracts
open PLpgSQL Advanced
open Lean (Json toJson)

section
open QueryTypeLimit

private def integerQuery : Plan := ⟨.integer,"expr","i",15⟩
private def labelQuery : Plan := ⟨.label,"expr","i",14⟩

#guard (certify integerQuery.body).isSome
#guard (certify labelQuery.body).isSome
#guard (certify ({integerQuery with count := 16} : Plan).body).isNone
#guard (certify ({labelQuery with index := "expr"} : Plan).body).isNone
#guard (certify ({labelQuery with target := "found"} : Plan).body).isNone
#guard items 0 == 1 && bytes 0 == 1
#guard items 15 + 2 == 65537 && bytes 15 + 2 == 131071
#guard delta .integer 14 == -32768 && fits .integer 14
#guard delta .integer 15 == -65536 && !fits .integer 15
#guard delta .label 13 == 16384 && fits .label 13
#guard delta .label 14 == 32768 && !fits .label 14
#guard (evaluate integerQuery none matches .missing)
#guard (evaluate labelQuery (some 17200) matches .tooLarge)
#guard (evaluate {integerQuery with count := 14} (some 17200) matches .accepted)
end

section
open TypeResolution

private def recordError (fields : List (Name × Nat)) : Option String :=
  (record? (toJson (Composite.mk 20000 20001 "public" "c" fields))).bind Outcome.error

#guard (record? .null).bind Outcome.error == some "42704"
#guard recordError [("a",23)] == some "42846"
#guard recordError [("a",23),("b",25),("c",25)] == some "42846"
#guard recordError [("a",23),("b",23)] == some "22P02"
#guard recordError [("a",23),("b",25)] == some "22P02"
#guard recordError [("a",23),("a",25)] == none
#guard recordError [("a",23),("b",20)] == none
#guard !pollingComplete 300 []
#guard !pollingComplete 300 [0,0]
#guard !pollingComplete 300 [0,2,3]
#guard pollingComplete 300 [0,0,1]
#guard pollingComplete 300 (List.replicate 300 0)
#guard !pollingComplete 300 (List.replicate 301 0)
#guard !pollingComplete 300 [9223372036854775808]
end

section
open ConversionRetry

private def first : Attempt := ⟨false,"00000",none,some 2,some [0,255]⟩
private def error : Attempt := ⟨false,"22021",some "invalid byte",none,none⟩
private def retry : Attempt := ⟨true,"00000",none,some 1,some [0]⟩

private def result (xs : List Attempt) :=
  run ⟨[0,255],"utf8","utf8",⟨"convert_input",true,false,some 17001,[17,25,25,16],[23,17],xs⟩⟩

#guard result [first] == some ⟨"00000","00000",some [0,255],none,none⟩
#guard result [error,retry] == some ⟨"22021","00000",some [0],some [255],some "invalid byte"⟩
#guard result [error,{retry with validLength := some 2}] ==
  some ⟨"22021","00000",some [0],some [],some "invalid byte"⟩
#guard result [error,{error with retry := true,sqlstate := "22P05"}] ==
  some ⟨"22021","22P05",none,none,none⟩
#guard (result [first,retry]).isNone
#guard (result [error]).isNone
#guard (result [{error with sqlstate := "57014"},retry]).isNone
#guard (result [error,{retry with validLength := some 3}]).isNone
#guard (result [error,{retry with output := some [256]}]).isNone
#guard (result [error,first]).isNone
#guard (result [error,retry,retry]).isNone
end

section
open StackCalls

private def frame : Frame := ⟨"outer_fn","start","end"⟩
private def program : Plan := ⟨[frame,⟨"inner_fn","before","after"⟩],"leaf_fn",true,"finished"⟩

#guard !overflow none
#guard !overflow (some (-1073741824)) && !overflow (some 1073741823)
#guard overflow (some (-1073741825)) && overflow (some 1073741824)
#guard exits ⟨program,none⟩ == ["after","end"]
#guard exits ⟨program,some 1073741824⟩ == []
#guard !plain "one more %"
#guard !localOK "sqlerrm"

private def fn (name : Name) (body : PLProgram) : Routine :=
  {schema := some "public",name,arguments := [⟨none,⟨.int,[]⟩,.input⟩],result := .scalar ⟨.int,[]⟩,
   body := .plpgsql body}
private def caller := fn "invoke_test" (wrapper "localvar" "read_context" "first" "last")
private def leaf := fn "read_context" (terminal "ctx" "ok" (some "x"))

#guard (chain? [caller,leaf]).any (·.caught)
#guard (chain? [caller,{leaf with name := "other"}]).isNone
#guard (chain? [caller,fn "read_context" (terminal "ctx" "ok" (some "ctx"))]).isNone
#guard (chain? [caller,fn "read_context" (terminal "ctx" "ok" none)]).any (!·.caught)
#guard (chain? [caller]).isNone
#guard StackedCall.Failure.division.state == "22012"
#guard (StackedCall.Failure.raised "error" "why" "try again").state == "P0001"
end

section
open CalleeSites

private def lookup : Inline :=
  ⟨"get_connection","request","consume","detail_msg","r","n","SELECT 1"⟩

#guard (inline? lookup.body).isSome
#guard (inline? ({lookup with callee := "pg_backend_pid"} : Inline).body).isNone
#guard (inline? ({lookup with detail := "n"} : Inline).body).isNone
#guard (inline? ({lookup with detail := "sqlstate"} : Inline).body).isNone
end

#guard (BackendPolling.count? [0]).any (·.val == 0)
#guard (BackendPolling.count? [1,1,0]).any (·.val == 2)
#guard (BackendPolling.count? [1]).isNone
#guard (BackendPolling.count? [2,0]).isNone
#guard (BackendPolling.count? [0,0]).isNone

private def fields : HandledField.Plan := ⟨"fn","arg","result","status",7,8⟩
private def callerWithFields : Routine :=
  {name := "read_status",schema := none,arguments := [⟨some "arg",HandledField.boolTy,.input⟩],
   result := .scalar HandledField.intTy,body := .plpgsql fields.body}

#guard (HandledField.project? callerWithFields).any (·.field == "status")
#guard (HandledField.project? {callerWithFields with result := .voidFunction}).isNone

end SQLean.Tests.PLCallContracts
