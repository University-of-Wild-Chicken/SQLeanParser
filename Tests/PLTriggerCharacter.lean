import SQLean.PLpgSQL.TriggerTransfer

namespace SQLean.Tests.PLTriggerCharacter
open Advanced PLpgSQL.TriggerTransfer

private def varying : CharacterField := ⟨false,some 3⟩
private def padded : CharacterField := ⟨true,some 3⟩

#guard varying.assign (some "界éx") == .character varying (some "界éx")
#guard varying.assign (some "界éx ") == .character varying (some "界éx")
#guard varying.assign (some "界éx\t") == .fault "22001"
#guard varying.assign (some "界éx\u00a0") == .fault "22001"
#guard varying.assign (some "a ") == .character varying (some "a ")
#guard padded.assign (some "a ") == .character padded (some "a  ")
#guard padded.assign (some "  a ") == .character padded (some "  a")
#guard padded.assign (some "    ") == .character padded (some "   ")
#guard padded.assign none == .character padded none
#guard padded.asText " a " == " a"
#guard varying.asText " a " == " a "
#guard (padded.acceptsImage "a ") == false
#guard (varying.acceptsImage "a ") == true
#guard (varying.acceptsImage "a   ") == false

private def bpchar : CharacterField := ⟨true,none⟩
#guard rowEq [(.character bpchar (some "a"),.character bpchar (some "a "))] == some true
#guard rowEq [(.character varying (some "a"),.character varying (some "a "))] == some false
#guard rowEq [(.character bpchar (some "a"),.character bpchar (some "a\u00a0"))] == some false
#guard rowEq [(.character bpchar none,.character bpchar none)] == none

private def e : Environment :=
  ⟨⟨"public","probe","insert","before",true,none,none⟩,⟨1,2,3,"tg",[]⟩,1,[],none⟩
private def ret := PLProgram.returnValue (.column none "new" none) .done
private def append (suffix : String) (next : PLProgram := ret) := PLProgram.assignField "new" "v"
  (.concat (.column (some "new") "v" none) (.literal (.text suffix))) next
private def result (field : CharacterField) (value : Option String) (command : PLProgram) :
    Option (Signal × Option Datum) := do
  let frame : Frame := {old := [("v",.character field none)],current := [("v",.character field value)]}
  let proof ← run? e 16 ⟨frame,[command]⟩
  return (proof.val.signal,proof.val.frame.current.lookup "v")

#guard result bpchar (some "a  ") (.assignField "new" "v" (.column (some "new") "v" none) ret) ==
  some (.returned (some "new"),some (.character bpchar (some "a  ")))
#guard result bpchar (some "a  ") (append "") ==
  some (.returned (some "new"),some (.character bpchar (some "a")))
#guard result varying (some "a ") (append "x") ==
  some (.returned (some "new"),some (.character varying (some "a x")))
#guard result padded (some "a  ") (append "x") ==
  some (.returned (some "new"),some (.character padded (some "ax ")))
#guard result padded (some "a  ") (append "x" (append "y")) ==
  some (.returned (some "new"),some (.character padded (some "axy")))
#guard result padded (some "a  ") (append "xxx" (append "")) ==
  some (.failed "22001",some (.character padded (some "a  ")))
#guard result padded none (append "xxxx") ==
  some (.returned (some "new"),some (.character padded none))

private def number (n : Option Int) (suffix : String) : Option (Signal × Option Datum) := do
  let frame : Frame := {old := [("v",.integer none)],current := [("v",.integer n)]}
  let proof ← run? e 16 ⟨frame,[append suffix]⟩
  return (proof.val.signal,proof.val.frame.current.lookup "v")

#guard number (some (-214748364)) "8" ==
  some (.returned (some "new"),some (.integer (some (-2147483648))))
#guard number (some 214748364) "8" ==
  some (.failed "22003",some (.integer (some 214748364)))
#guard number (some 1) "_trig_update" ==
  some (.failed "22P02",some (.integer (some 1)))
#guard number none "_trig_update" == some (.returned (some "new"),some (.integer none))
#guard concatenate? (.integer (some 1)) (.integer (some 2)) == none
#guard concatenate? (.text (some "x")) (.integer (some (-4))) == some (.text (some "x-4"))

end SQLean.Tests.PLTriggerCharacter
