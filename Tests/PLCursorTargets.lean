import SQLean.PLpgSQL.Spec

namespace SQLean.Tests
open Advanced PLpgSQL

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
