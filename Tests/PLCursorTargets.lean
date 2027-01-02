import SQLean.PLpgSQL.Checker

namespace SQLean.Tests
open Advanced PLpgSQL

example : Int4Fetch.convert none = .ok none := rfl
example : Int4Fetch.convert (some (-2147483648)) = .ok (some (-2147483648)) := rfl
example : Int4Fetch.convert (some 2147483647) = .ok (some 2147483647) := rfl
example : Int4Fetch.convert (some 2147483648) = .error "22003" := (Int4Fetch.overflow _).mpr (by decide)
example : Int4Fetch.convert (some (-2147483649)) = .error "22003" := (Int4Fetch.overflow _).mpr (by decide)

namespace CursorTargets
open SelectContract BigintCapture

example : Width.int2.store true (some (-32768)) = .ok (some (-32768)) := rfl
example : Width.int2.store true (some 32767) = .ok (some 32767) := rfl
example : Width.int2.store true (some (-32769)) = .error "22003" := (smallOverflow _ _).mpr (by decide)
example : Width.int2.store true (some 32768) = .error "22003" := (smallOverflow _ _).mpr (by decide)
example : Width.int4.store true (some 32768) = .ok (some 32768) := rfl
example (w : Width) : w.store true none = .ok none := rfl
example (w : Width) : w.store false none = .error "22004" := rfl

/-- A non-null projection still permits an empty FETCH or SELECT INTO.
An initialized NOT NULL local cannot retain its old value on a miss. -/
example {ctx : Context} {locals : Locals} {col : OutputColumn} {n : Name} {dst : Local}
    (binding : locals.find? (·.name == n) = some dst) (required : dst.type.nullable = false) :
    ¬ Nonempty (Slot ctx locals col n) := by
  rintro ⟨slot⟩
  have eq := Option.some.inj (slot.binding.symm.trans binding)
  have safe := slot.nullable
  rw [eq,required] at safe
  contradiction

private def supplied : Context :=
  {result := some .int32, catalog := [{name := "r", columns := [{name := "v",type := ⟨.bigInt,[]⟩}]}]}
private def count : OutputColumn := {name := "count",type := ⟨.int64,false⟩}
private def small : Local := ⟨"m",⟨.smallInt,true⟩,false,none⟩
private def regular : Local := ⟨"n",⟨.int32,true⟩,false,none⟩

#guard (certify? supplied [small] [count] ["m"]).isSome
#guard (certify? supplied [regular] [count] ["n"]).isSome
#guard (certify? supplied [regular,small] [count,count] ["n","m"]).isSome
#guard (certify? supplied [regular,{regular with name := "m"}] [count,count] ["n","m"]).isSome
#guard (certify? supplied [small] [{count with type := ⟨.int64,true⟩}] ["m"]).isSome
#guard (certify? supplied [small] [{count with type := ⟨.int32,false⟩}] ["m"]).isNone
#guard (certify? supplied [regular,small] [count,count] ["m","m"]).isNone
#guard (certify? supplied [regular,small] [count] ["n","m"]).isNone
#guard (certify? supplied [regular,small] [count,count] ["n"]).isNone
#guard (certify? supplied [regular,small] [count,count] ["n","missing"]).isNone
#guard (certify? supplied [regular,{small with constant := true},small] [count,count] ["n","m"]).isNone
#guard (certify? supplied [regular,{small with type := ⟨.smallInt,false⟩}] [count,count] ["n","m"]).isNone
#guard (certify? {supplied with catalog := []} [small] [count] ["m"]).isNone
#guard (certify? {supplied with records := [("m",[count])]} [small] [count] ["m"]).isNone
#guard (certify? {supplied with scalarAliasSeen := true} [small] [count] ["m"]).isNone
#guard (certify? {supplied with argumentAliases := [("m","$1")]} [small] [count] ["m"]).isNone

end CursorTargets

/-- ONLY and an explicit descendant scan can select different physical rows.
Their declared row type is determined by the same named target. -/
example (ctx : Context) (c : PLPositionedClauses) (mode : TruncateInheritance)
    (assignments : List Advanced.Assignment) :
    writeOrigin? ctx (.updateRows none "t" none assignments {c with inheritance := mode}) =
      writeOrigin? ctx (.update none "t" none assignments) := rfl

example (c : PLPositionedClauses) (mode : TruncateInheritance) :
    (PLPositionedWrite.deleteRows (some "public") "t" none {c with inheritance := mode}).clauses.inheritance =
      mode := rfl

example (c : PLPositionedClauses) :
    (PLPositionedWrite.deleteRows none "t" none {c with inheritance := .only}).command =
    (PLPositionedWrite.deleteRows none "t" none {c with inheritance := .explicitDescendants}).command := rfl

example (c : PLPositionedClauses) :
    PLPositionedWrite.deleteRows none "t" none {c with inheritance := .only} ≠
    PLPositionedWrite.deleteRows none "t" none {c with inheritance := .explicitDescendants} := by
  intro h
  have := congrArg (fun w => w.clauses.inheritance) h
  cases this

end SQLean.Tests
