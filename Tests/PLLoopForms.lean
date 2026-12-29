import SQLean.AdvancedPretty
import SQLean.PostgresScript.PLDefinition

namespace SQLean.Tests.PLLoopForms
open Advanced PostgresScript.PLDefinition

private def change :=
  "UPDATE dst SET (c.x,a[1].x)=(SELECT 2,3) RETURNING (c).x AS x,(a[1]).x AS y"
private def upsert :=
  "INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET c.x=2,a[1].x=3 RETURNING (c).x,(a[1]).x"
private def changed := "WITH changed(x,y) AS (" ++ upsert ++ ") SELECT x,y FROM changed"

private def loopBlock (cmd : String) (target := "r") : String :=
  "BEGIN FOR " ++ target ++ " IN " ++ cmd ++ " LOOP NULL; END LOOP; NULL; END"

private def sameLoop (cmd : String) : Bool := Id.run do
  let .ok tree := Advanced.parseMutationTree cmd | return false
  let .ok block := Advanced.parsePLBlock (loopBlock cmd) | return false
  return block == .forRows none [("r",none)] (.mutationRows tree) (.skip .done) (.skip .done)

#guard sameLoop change
#guard sameLoop changed
#guard sameLoop upsert
#guard sameLoop "UPDATE ONLY dst SET c.x=1 RETURNING 'LOOP' AS \"loop\""
#guard sameLoop "UPDATE dst SET a[1].x=(SELECT 3) RETURNING (a[1]).x"
#guard sameLoop "INSERT INTO dst(c.x,a[1].x) VALUES(2,3) RETURNING id"
#guard sameLoop "DELETE FROM ONLY dst WHERE id=1 RETURNING id"
#guard sameLoop "MERGE INTO dst USING src ON dst.id=src.id WHEN MATCHED THEN UPDATE SET c.x=1"

#guard (Advanced.parsePLBlock (loopBlock change "r.x,r.y")).toOption.any fun block =>
  block matches .forRows none [("r",some "x"),("r",some "y")] (.mutationRows (.update ..)) _ _
#guard (Advanced.parsePLBlock (loopBlock changed "vx,vy")).toOption.any fun block =>
  block matches .forRows none [("vx",none),("vy",none)] (.mutationRows (.common ..)) _ _

private def openCursor (source : String) := "BEGIN OPEN cur NO SCROLL FOR " ++ source ++ "; END"

private def sameCursor (cmd : String) : Bool := Id.run do
  let .ok tree := Advanced.parseMutationTree cmd | return false
  let .ok opened := Advanced.parsePLBlock (openCursor cmd) | return false
  let .ok declared := Advanced.parsePLBlock ("DECLARE cur CURSOR IS " ++ cmd ++ "; BEGIN NULL; END") | return false
  let source := PLRowSource.mutationRows tree
  return opened == .openRows "cur" (some false) source .done &&
    declared == .declared [.cursorStatement "cur" none source []] (.skip .done) .done

#guard sameCursor change
#guard sameCursor changed
#guard (Advanced.parsePLBlock ("BEGIN OPEN blk.cur FOR " ++ change ++ "; END")).toOption.any fun block =>
  block matches .qualifiedCursor "blk" "cur" (.openFor none (.mutationRows (.update ..))) .done
#guard (Advanced.parsePLBlock ("DECLARE cur CURSOR (k dst.id%TYPE) FOR " ++ change ++ "; BEGIN NULL; END")).toOption.any fun block =>
  block matches .declared [.anchoredCursor "cur" none (.mutationRows (.update ..)) [_]] _ .done

-- A compact command keeps its original node. Broken SQL cannot turn into a rich row source.
#guard (Advanced.parsePLBlock (loopBlock "SELECT 1")).toOption.any (fun b => b matches .forQuery ..)
#guard (Advanced.parsePLBlock (loopBlock "UPDATE dst SET id=1 RETURNING id")).toOption.any fun b =>
  b matches .forRows _ _ (.statement (.update _)) _ _
#guard (Advanced.parsePLBlock (loopBlock "WITH x AS (DELETE FROM dst RETURNING id) SELECT * FROM x")).toOption.any fun b =>
  b matches .forRows _ _ (.withCommand _) _ _
#guard (Advanced.parsePLBlock (loopBlock "UPDATE dst SET c.x= RETURNING id")).toOption.isNone
#guard (Advanced.parsePLBlock (openCursor "UPDATE dst SET (c.x,a[1].x)=ROW(2,)")).toOption.isNone
#guard (Advanced.parsePLBlock (loopBlock (change ++ "; NULL;"))).toOption.isNone

#guard (Advanced.parsePLBlock (openCursor ("WITH a AS (SELECT 1) WITH b AS (SELECT 2) " ++ change))).toOption.isNone
#guard (Advanced.parsePLBlock (loopBlock "merge")).toOption.any fun b =>
  b matches .forCursor none "r" "merge" _ _ []
#guard (Advanced.parsePLBlock (loopBlock "merge .. 5")).toOption.any (fun b => b matches .forRange ..)

-- Compilation recovers the same written SQL from the body at its original byte offsets.
private def recovered (stored cmd : String) (op : Op) : Bool := Id.run do
  let .ok block := Advanced.parsePLBlock stored | return false
  let .ok tree := Advanced.parseMutationTree cmd | return false
  let some parsed := sourceBlock? stored | return false
  let some first := parsed.steps.head? | return false
  return first.op == op && (Advanced.parseMutationTree first.sql).toOption == some tree &&
    decide (corresponds block (parsed.steps.map (·.op)))

#guard recovered (loopBlock change) change (.forRows ["r"])
#guard recovered (loopBlock changed "vx,vy") changed (.forRows ["vx","vy"])
#guard recovered (openCursor change) change (.openQuery "cur")

end SQLean.Tests.PLLoopForms
