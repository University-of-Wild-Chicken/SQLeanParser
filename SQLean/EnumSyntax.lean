import SQLean.SyntaxBase

namespace SQLean.Advanced

inductive EnumPlacement where
  | before (label : String)
  | after (label : String)
  deriving Repr, BEq, Inhabited

inductive EnumEdit where
  | create (labels : List String)
  | add (label : String) (ifNotExists : Bool) (placement : Option EnumPlacement)
  | rename (oldName newName : String)
  deriving Repr, BEq, Inhabited

structure EnumDDL where
  schema : Option Name
  name : Name
  edit : EnumEdit
  database : Option Name := none
  deriving Repr, BEq, Inhabited

end SQLean.Advanced
