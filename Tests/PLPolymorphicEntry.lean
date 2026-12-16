import SQLean.PLpgSQL.PolymorphicEntry

/-! Execute the certified PL programs on concrete typed frames. The
integer frame binds a zero-based array and the canonical range [2,6). -/
namespace SQLean.Tests.PLPolymorphicEntry
open SQLean
open SQLean.PLpgSQL.PolymorphicEntry
open SQLean.RoutineContract
open SQLean.RoutineContract.OutputShape
open SQLean.RoutineContract.ContainerBody
open Lean (toJson Json)

private abbrev carrier (_ : Bool) := Int

private def sample (i : Nat) : (s : Shape) → Option (Cell carrier s)
  | .elem _ => some (7 + (i : Int))
  | .array _ => some ⟨0,[some 3,some 8]⟩
  | .range _ => some (some ⟨some ⟨2,true⟩,some ⟨6,false⟩⟩)
  | _ => none

private def env (r : Advanced.Routine) (nulls : Bool) : Frame r carrier :=
  {read := fun {s} x => if nulls then none else sample x.index s
   display := fun _ x => toString x
   asText := fun _ x => toString x}

private def chosen (r : Advanced.Routine) : Binding r :=
  {element := fun _ => .int32
   range := fun _ => .catalogAtom .int4range
   multi := fun _ => .catalogAtom .int4multirange
   scalar := by intro b; simp [ArrayElement]; rfl
   linked := by intro b e _; exact ⟨rfl,rfl,by decide⟩}

private def outputRow : ContainerBody.Result carrier → Json
  | ⟨.elem _,v⟩ => toJson (show Option Int from v)
  | ⟨.array _,v⟩ => toJson (v.map fun a => (a.lower,a.cells))
  | ⟨.range _,v⟩ => toJson (show Option Int × Option Int from (endpoint false v,endpoint true v))
  | ⟨.multi _,v⟩ => toJson (v.map fun xs => xs.map fun s =>
      (s.lower.map (fun x => x.value),s.upper.map (fun x => x.value)))
  | _ => .null

private def inputs (nulls : Bool) : (op : Operation) → op.input Int
  | .plus _ | .pair .. =>
    if nulls then ⟨.i32,none,by simp⟩ else ⟨.i32,some 2147483647,by simp [Width.bound]⟩
  | .enumText _ =>
    if nulls then ⟨["blue"],none,by simp⟩ else ⟨["blue"],some "blue",by simp⟩
  | .constant _ => if nulls then none else some 42
  | .notice .. => if nulls then none else some "42"
  | .grow =>
    if nulls then (none,none,none) else (some ⟨0,[some 2,some 3]⟩,some 9,some 2)

private def outputValue : (op : Operation) → op.output Int → Json
  | .plus _, v => toJson (show Option Int from v)
  | .pair .., v => toJson (v.lower,v.cells)
  | .grow, v => toJson (v.lower,v.cells)
  | .constant _, v => toJson (show Bool from v)
  | .notice .., v => toJson (show String × Bool from v)
  | .enumText _, v => toJson (show Option String from v)

private def args {r : Advanced.Routine} {p : Advanced.PLProgram} (nulls : Bool) :
    (b : Body r p) → b.inputs carrier
  | .straight _ => (chosen r,env r nulls)
  | .selected s => inputs nulls s.operation

private def present {r : Advanced.Routine} {p : Advanced.PLProgram} :
    (b : Body r p) → b.outputs carrier → Json
  | .straight _, row => toJson (row.map outputRow)
  | .selected s, v => outputValue s.operation v

private def exercise {r : Advanced.Routine} (w : SQLean.PLpgSQL.PolymorphicEntry.Witness r) (nulls : Bool) : Json :=
  match w.invoke carrier (args nulls w.body) with
  | none => "ERROR"
  | some .bypass => "skipped"
  | some (.entered (.error e)) => toJson e
  | some (.entered (.ok x)) => present w.body x

private def check (head program presentValue missingValue : String) : Bool := Id.run do
  let sql := "CREATE FUNCTION symbol" ++ head ++ " AS $$" ++ program ++ "$$ LANGUAGE plpgsql"
  let .ok (.routine r) := Advanced.parse sql | return false
  let some w := PLpgSQL.PolymorphicEntry.certify r | return false
  return (exercise w false).compress == presentValue && (exercise w true).compress == missingValue

#guard check "(arg anyarray) RETURNS anyarray STRICT"
  "DECLARE v arg%TYPE; BEGIN v := array_fill(arg[1], ARRAY[3]); RETURN v; END"
  "[[1,[8,8,8]]]" "\"skipped\""

#guard check "(x anyelement, OUT y anyelement, OUT z anyarray)"
  "BEGIN y := x; z := ARRAY[y,y]; RETURN; END"
  "[7,[1,[7,7]]]" "[null,[1,[null,null]]]"

#guard check "(x anycompatiblerange) RETURNS anycompatiblearray"
  "BEGIN RETURN ARRAY[lower(x),upper(x)]; END"
  "[[1,[2,6]]]" "[[1,[null,null]]]"

#guard check "(x anyrange) RETURNS anymultirange"
  "BEGIN RETURN multirange(x); END"
  "[[[2,6]]]" "[null]"

#guard check "(x anycompatiblerange, y anycompatiblearray) RETURNS anycompatiblerange"
  "BEGIN RETURN x; END"
  "[[2,6]]" "[[null,null]]"

#guard check "(a anyelement, b anyarray, c anycompatible, d anycompatible, OUT x anyarray, OUT y anycompatiblearray)"
  "BEGIN x := a || b; y := ARRAY[c,d]; END"
  "[[0,[7,3,8]],[1,[9,10]]]" "[[1,[null]],[1,[null,null]]]"

#guard check "(a anyarray, v anyelement, n int) RETURNS anyarray"
  "BEGIN IF a IS NULL THEN RETURN ARRAY[v]; END IF; IF array_upper(a,1) < n THEN RETURN a || v; END IF; RETURN a; END"
  "[0,[2,3,9]]" "[1,[null]]"

#guard check "(x anyelement) RETURNS anyelement"
  "BEGIN RETURN x + 1; END"
  "\"22003\"" "null"

#guard check "(x anyelement) RETURNS anyarray"
  "BEGIN RETURN ARRAY[x + 0, x + 1]; END"
  "\"22003\"" "[1,[null,null]]"

#guard check "(anyenum) RETURNS text"
  "BEGIN RETURN $1::text || '!'; END"
  "\"blue!\"" "null"

#guard check "(anyelement) RETURNS boolean"
  "BEGIN RAISE NOTICE 'value %', $1; RETURN false; END"
  "[\"value 42\",false]" "[\"value <NULL>\",false]"

#guard check "(anyelement) RETURNS boolean STRICT"
  "BEGIN RETURN true; END"
  "true" "\"skipped\""

end SQLean.Tests.PLPolymorphicEntry
