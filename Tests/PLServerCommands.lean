import SQLean.PLpgSQL.ServerCommands

namespace SQLean.Tests.PLServerCommands
open PLpgSQL.ServerCommands Advanced

private def d : Session := ⟨"test-Db 1", some 65000⟩
#guard d.legal
#guard !(Session.legal ⟨"a'b",none⟩)
#guard !(Session.legal ⟨"a",some 65536⟩)
#guard render d [.literal "'",.database,.literal ":",.port,.literal "'"] == some "'test-Db 1:65000'"
#guard render {d with port := none} [.port] == none
#guard Template.bind ⟨"s",.alter⟩ {d with port := none} ==
  some (.serverAlter "s" none [.set "dbname" d.database])
#guard Template.bind ⟨"s",.create false true "w"⟩ d == some
  (.serverCreate "s" false none none "w" [.add "port" "65000",.add "dbname" d.database])
#guard (parse? "CREATE SERVER s FOREIGN DATA WRAPPER w; SELECT 1").isNone
#guard (template? [.literal "ALTER SERVER s OPTIONS (SET dbname 'sqlean_db_a')"]).isNone
#guard (template? [.literal "ALTER SERVER s OPTIONS (SET service '",.database,.literal "')"]).isNone

private def create (n : String) (skip := false) : Advanced.Expr :=
  let hd := "CREATE SERVER " ++ (if skip then "IF NOT EXISTS " else "") ++ n ++
    " FOREIGN DATA WRAPPER demo OPTIONS (port '"
  .concat (.concat (.concat (.concat (.literal (.text hd))
    (.call ["current_setting"] [.literal (.text "port")])) (.literal (.text "', dbname '")))
    (.call ["current_database"] [])) (.literal (.text "')"))
private def alter := Advanced.Expr.concat
  (.concat (.literal (.text "ALTER SERVER s OPTIONS (SET dbname '")) (.call ["current_database"] []))
  (.literal (.text "')"))
private def state : ForeignContract.State :=
  ⟨"alice","alice",["alice"],true,[⟨"demo","alice",none,none,[],true⟩],[],[]⟩
private def body (commands : List Advanced.Expr) := commands.foldr
  (fun e tail => PLProgram.executeSQL (.runtime e) [] .discard tail) .done

private def outcome (commands : List Advanced.Expr) (session := d) : Option (Nat × String) := do
  let w ← certify (body commands)
  let r ← run? session state (by decide) w.plans
  return (r.trace.length,match r.out with
    | .failure sqlstate => sqlstate
    | .success after => String.intercalate "," (after.servers.map (·.name)))

#guard (certify .done).isNone
#guard (certify (.executeSQL (.runtime alter) [.literal (.int 1)] .discard .done)).isNone
#guard outcome [create "s",alter,create "q"] == some (3,"s,q")
#guard outcome [create "s",create "s",create "q"] == some (2,"42710")
#guard outcome [create "s",create "s" true,create "q"] == some (3,"s,q")
#guard outcome [alter,create "s"] {d with port := none} == some (1,"42704")
#guard outcome [create "s"] {d with port := none} == none
#guard (outcome [create "s",.call ["unbound"] []]).isNone

end SQLean.Tests.PLServerCommands
