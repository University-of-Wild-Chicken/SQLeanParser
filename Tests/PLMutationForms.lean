import SQLean.AdvancedPretty
import SQLean.PLpgSQL.Flow
import SQLean.PostgresScript.PLDefinition

namespace SQLean.Tests.PLMutationForms
open Advanced PLpgSQL PostgresScript.PLDefinition

/-- RETURN QUERY appends rows, then control continues with the suffix. -/
example : Reaches (.mutationRows tree dest next) result ↔ Reaches next result := by
  constructor
  · intro step
    cases step with
    | mutationRows rest => exact rest
  · exact Reaches.mutationRows

example : outcomes (.mutationRows tree dest next) = outcomes next := rfl

private def block (sql : String) : Option PLProgram :=
  (Advanced.parsePLBlock ("BEGIN " ++ sql ++ "; END")).toOption

private def consumes (command : String) (d : PLDestination) (body : String) : Bool := Id.run do
  let .ok tree := Advanced.parseMutationTree command | return false
  return block body == some (.mutationRows tree d .done)

private def upsert :=
  "INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET (c.x,a[1].x)=(SELECT 2,3) RETURNING (c).x,(a[1]).x"
private def changed := "WITH changed(u,v) AS (" ++ upsert ++ ") SELECT u,v FROM changed"

#guard consumes upsert .returnRows ("RETURN QUERY " ++ upsert)
#guard consumes changed .returnRows ("RETURN QUERY " ++ changed)
#guard consumes changed (.into true ["vx","vy"]) (changed ++ " INTO STRICT vx,vy")
#guard consumes changed (.into false ["vx","vy"])
  ("WITH changed(u,v) AS (" ++ upsert ++ ") SELECT u,v INTO vx,vy FROM changed")
#guard consumes upsert (.intoFields false [("r",some "vx"),("r",some "vy")]) (upsert ++ " INTO r.vx,r.vy")
#guard consumes "WITH src AS (VALUES(1)) INSERT INTO dst(id) TABLE src RETURNING id"
  (.into false ["x"]) "WITH src AS (VALUES(1)) INSERT INTO dst(id) TABLE src RETURNING id INTO x"
#guard consumes "DELETE FROM dst RETURNING id" .returnRows "RETURN QUERY DELETE FROM dst RETURNING id"
#guard consumes "INSERT INTO dst(c.x) VALUES(2)" .discard "INSERT INTO dst(c.x) VALUES(2)"
#guard consumes "UPDATE dst SET id=2 RETURNING 'INTO' AS \"into\"" .returnRows
  "RETURN QUERY UPDATE dst SET id=2 RETURNING 'INTO' AS \"into\""

#guard (block (changed ++ " INTO x,y; RETURN NEXT")).any fun b =>
  b matches .mutationRows (.common false [_] (.selectQuery _ none)) (.into false ["x","y"]) (.returnNextOutputs .done)
#guard (block "INSERT INTO dst(id) VALUES(1) RETURNING id INTO x").any fun b =>
  b matches .mutation (.insert _) (some (false,["x"])) .done
#guard (block "UPDATE dst SET (x,y)=ROW(1,2) RETURNING x INTO z").any fun b =>
  b matches .writeTree (.update ..) (some (false,[("z",none)])) .done
#guard (block "RETURN QUERY SELECT 1,2").any (fun b => b matches .returnRows _ .done)
#guard (block "RETURN QUERY SELECT 1 INTO tab").any (fun b => b matches .returnIntoRelation ..)
#guard (block (changed ++ " INTO x,y INTO a,b")).isNone
#guard (block (upsert ++ " INTO")).isNone
#guard (block "RETURN QUERY UPDATE dst SET (c.x,a[1].x)=ROW(2,) RETURNING id").isNone

private def compiledOperand (body : String) (expected : PLDestination) : Bool := Id.run do
  let stored := "BEGIN " ++ body ++ "; END"
  let some program := block body | return false
  let .mutationRows tree dest .done := program | return false
  let some parts := sourceBlock? stored | return false
  let [step] := parts.steps | return false
  let .ok parsed := Advanced.parseMutationTree step.sql | return false
  return dest == expected && parsed == tree && decide (corresponds program [step.op])

#guard compiledOperand (changed ++ " INTO STRICT vx,vy") (.into true ["vx","vy"])
#guard compiledOperand ("RETURN QUERY " ++ upsert) .returnRows

end SQLean.Tests.PLMutationForms
