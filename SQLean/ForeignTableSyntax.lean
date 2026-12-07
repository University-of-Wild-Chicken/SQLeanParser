import SQLean.SyntaxBase

namespace SQLean.Advanced

structure ForeignField (type : Type) where
  name : Name
  dataType : type
  options : List (Name × String)
  collation : Option (List Name)
  notNull : Bool
  defaultValue : Option Int
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ImportFilter where
  | all
  | limit (tables : List Name)
  | except (tables : List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
