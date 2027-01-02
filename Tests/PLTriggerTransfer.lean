import SQLean.PLpgSQL.TriggerTransfer

namespace SQLean.Tests.PLTriggerTransfer
open PLpgSQL.TriggerTransfer Advanced

#guard bounded 2147483647 == .integer (some 2147483647)
#guard bounded (-2147483649) == .fault "22003"
#guard arithmetic (· * ·) (some (-2147483648)) (some (-1)) == .fault "22003"
#guard arithmetic (· + ·) (some 2147483647) none == .integer none
#guard intInput? (some "bad") == some (.fault "22P02")
#guard fill "%" "<NULL>" "id=%, label=%" [.integer (some 3),.text none] == some "id=3, label=<NULL>"
#guard fill "%s" "" "row %s%s" [.integer (some 3),.text none] == some "row 3"
#guard (fill "%s" "" "%s %s" [.text none]).isNone
#guard recordText [("n",.integer none),("s",.text (some ""))] == "(,\"\")"
#guard recordText [("n",.integer (some 7)),("s",.text (some "a,b"))] == "(7,\"a,b\")"
#guard rowEq [(.text none,.text none)] == none
#guard rowEq [(.text none,.text none),(.text (some "a"),.text (some "b"))] == some false
#guard rowEq [(.integer (some 7),.integer (some 7))] == some true

private def row : Row := [("id",.integer (some 1)),("txt",.text none)]
private def e : Environment :=
  ⟨⟨"public","probe","insert","before",true,none,none⟩,⟨1,2,3,"tg",[]⟩,1,[],none⟩
private def frame : Frame := {old := row.map (fun (n,v) => (n,v.nul)),current := row}
private def ret := PLProgram.returnValue (.column none "new" none) .done
private def plus := PLProgram.assignField "new" "id"
  (.binary .add (.column (some "new") "id" none) (.literal (.int 1))) ret
private def pick (b : Bool) := PLProgram.branch (.literal (.bool b)) plus .done (.returnValue .null .done)
private def observe (p : PLProgram) : Option (Signal × Option Row) := do
  let proof ← run? e 16 ⟨frame,[p]⟩
  return (proof.val.signal,effective? e.site frame proof.val)

#guard observe (pick true) == some (.returned (some "new"),some [("id",.integer (some 2)),("txt",.text none)])
#guard observe (pick false) == some (.returned none,none)
#guard observe .done == some (.failed "2F005",none)
#guard (run? e 0 ⟨frame,[ret]⟩).isNone
#guard (observe (.assignField "new" "absent" (.literal (.int 3)) ret)).isNone

private def reachedAppend (i : Option Int) (cell : Datum) (dst := "a") : Option Signal := do
  let current := [("i",Datum.integer i)]
  let f : Frame := {old := [("i",.integer none)],current,locals := [("a",cell)]}
  let expr := Advanced.Expr.call ["array_append"] [.column none "a" none,.column none "new" none]
  let cond := Advanced.Expr.binary .eq (.column (some "new") "i" none) (.literal (.int 1))
  let p := PLProgram.branch cond (.assign dst expr .done) .done ret
  let proof ← run? e 16 ⟨f,[p]⟩
  return proof.val.signal

#guard reachedAppend (some 1) (.vector none) == some (.failed "42883")
#guard reachedAppend (some 1) (.vector (some ["ok"])) == some (.failed "42883")
#guard reachedAppend (some 2) (.vector none) == some (.returned (some "new"))
#guard reachedAppend none (.vector none) == some (.returned (some "new"))
#guard (reachedAppend (some 1) (.text none)).isNone
#guard (reachedAppend (some 1) (.vector none) "other").isNone

private def item (key val : Option Int) : Row := [("id",.integer key),("n",.integer val)]
private def two : List Comparison := [⟨"id",.integer (some 2)⟩]
private def input := [item (some 2) none,item none (some 5),item (some 2) (some 4)]
#guard deleted two input == [item none (some 5)]
#guard deleted [⟨"id",.integer none⟩] input == input
#guard (match update? two "n" (.shift 1) input with
  | some (.ok result) => result == [item (some 2) none,item none (some 5),item (some 2) (some 5)]
  | _ => false)
#guard (match update? two "n" (.shift 1) (input ++ [item (some 2) (some 2147483647)]) with
  | some (.error "22003") => true
  | _ => false)
#guard (match update? two "n" (.shift 1) [item (some 3) (some 2147483647)] with
  | some (.ok [unchanged]) => unchanged == item (some 3) (some 2147483647)
  | _ => false)

private def insert := Advanced.Expr.concat
  (.concat (.literal (.text "insert into dest values (")) (.cast (.column (some "new") "id" none) ⟨.text,[]⟩))
  (.literal (.text ")"))
private def handler (state : String) := PLProgram.handled []
  (.executeSQL (.runtime insert) [] .discard .done)
  (.last [.sqlstate state] (.returnValue .null .done)) ret
private def withAbsent (state : String) : Option Signal := do
  let out ← run? {e with absent := ["dest"]} 16 ⟨frame,[handler state]⟩
  return out.val.signal
#guard withAbsent "42P01" == some (.returned none)
#guard withAbsent "U9999" == some (.failed "42P01")
#guard (withAbsent "42000").isNone

private def argsResult (args : List String) : Option Bool := do
  let ref := fun n => Advanced.Expr.column none n none
  let append := fun x => PLProgram.assign "dst" (.concat (ref "dst") x) .done
  let body := PLProgram.branch (.binary .gt (ref "i") (.literal (.int 0)))
    (append (.literal (.text ", "))) .done
    (append (.subscript (ref "tg_argv") [.index (ref "i")]))
  let loopBody := PLProgram.forRange none "i" false (.literal (.int 0))
    (.binary .sub (ref "tg_nargs") (.literal (.int 1))) none body ret
  let env := {e with binding := {e.binding with arguments := args}}
  let initial := {frame with locals := [("dst",.text (some ""))],found := args.isEmpty}
  let out ← run? env 16 ⟨initial,[loopBody]⟩
  return out.val.frame.found
#guard argsResult [] == some false
#guard argsResult ["a","b"] == some true

end SQLean.Tests.PLTriggerTransfer
