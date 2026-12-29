import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import SQLean.PLpgSQL.Flow

namespace SQLean.Tests.PLQualifiedLoops
open Advanced PLpgSQL

private def loop (header : String) : Option PLProgram :=
  (parsePLBlock ("BEGIN <<scan>> " ++ header ++ " LOOP NULL; END LOOP scan; NULL; END")).toOption

private def current := some "scan"
private def target (n : String) : PLLoopTarget := ⟨some "src","r",some n⟩

-- The loop label, the cursor's declaring block and the implicit record are distinct.
#guard loop "FOR rec IN src.cur" ==
  some (.forQualifiedCursor current "rec" "src" "cur" (.skip .done) (.skip .done))
#guard loop "FOR rec IN \"src.cur\"" ==
  some (.forCursor current "rec" "src.cur" (.skip .done) (.skip .done))
#guard loop "FOR rec IN \"A.B\".\"C.Q\"" ==
  some (.forQualifiedCursor current "rec" "A.B" "C.Q" (.skip .done) (.skip .done))
#guard (loop "FOR rec IN src.cur(2)").any fun b =>
  b matches .forQualifiedCursor _ "rec" "src" "cur" _ _ [.positional _]
#guard (loop "FOR rec IN src.cur(v:=2)").any fun b =>
  b matches .forQualifiedCursor _ "rec" "src" "cur" _ _ [.named "v" _ .assignment]
#guard (loop "FOR i IN src.lo .. src.hi").any (fun b => b matches .forRange ..)

private def written (sql : String) : Bool := Id.run do
  let .ok tree := parseMutationTree sql | return false
  return loop ("FOR src.r.x,src.r.y IN " ++ sql) ==
    some (.forQualifiedRows current [target "x",target "y"] (.mutationRows tree) (.skip .done) (.skip .done))

#guard written "UPDATE dst SET (c.x,a[1].x)=(SELECT 2,3) RETURNING (c).x,(a[1]).x"
#guard written "INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET c.x=2,a[1].x=3 RETURNING (c).x,(a[1]).x"
#guard written "WITH q AS (UPDATE dst SET c.x=1 RETURNING id) SELECT id,id FROM q"

private def mixed : Bool := Id.run do
  let some (.forQualifiedRows label refs (.statement (.query _)) _ _) :=
    loop "FOR src.r.x,local_value,r.y IN SELECT 1,2,3" | return false
  return label == current && refs == [target "x",⟨none,"local_value",none⟩,⟨none,"r",some "y"⟩]

#guard mixed
#guard (loop "FOR src.r.x IN EXECUTE 'SELECT 2'").any fun b =>
  b matches .forQualifiedRows _ [_] (.dynamic ..) _ _
#guard (loop "FOR src.r.x IN EXPLAIN SELECT 1").any fun b =>
  b matches .forQualifiedRows _ [_] (.plan ..) _ _
#guard (loop "FOREACH src.r.x SLICE 1 IN ARRAY ARRAY[[1,2]]").any fun b =>
  b matches .forQualifiedEach (some "scan") [⟨some "src","r",some "x"⟩] 1 _ _ _
#guard (loop "FOREACH r.x IN ARRAY ARRAY[1]").any (fun b => b matches .forEachTargets ..)
#guard (loop "FOR r.x,r.y IN SELECT 1,2").any (fun b => b matches .forRows ..)
#guard (loop "FOR r IN src.cur(v=>1)").isNone
#guard (loop "FOR a,b IN src.cur").isNone
#guard (loop "FOR r IN src.cur.more").isNone
#guard (loop "FOR src.r.x.extra IN SELECT 1").isNone
#guard (loop "FOR src.r.x IN 1 .. 2").isNone
#guard (parsePLBlock "BEGIN <<a>> FOR r IN src.cur LOOP NULL; END LOOP b; END").toOption.isNone

-- The surrounding loop label alone routes EXIT and CONTINUE.
example : outcomes (.forQualifiedCursor label n scope cursor body next args) =
    outcomes (.forCursor label n cursor body next args) := rfl
example : outcomes (.forQualifiedRows label targets src body next) =
    outcomes (.forRows label [] src body next) := rfl
example : outcomes (.forQualifiedEach label targets slice array body next) =
    outcomes (.forEachTargets label [] slice array body next) := rfl
example : FallsThrough (.forQualifiedCursor none "r" "src" "cur" (.returnValue .null .done) .done) :=
  .qualifiedCursorDone .done
example : FallsThrough (.forQualifiedRows none targets src (.returnValue .null .done) .done) :=
  .qualifiedRowsDone .done
example : FallsThrough (.forQualifiedEach none targets slice array (.returnValue .null .done) .done) :=
  .qualifiedEachDone .done

end SQLean.Tests.PLQualifiedLoops
