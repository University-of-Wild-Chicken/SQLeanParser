import SQLean.SyntaxBase

namespace SQLean.Advanced

structure IndexColumn where
  name : Name
  collation : Option (List Name) := none
  opclass : Option (List Name) := none
  descending : Option Bool := none
  nullsFirst : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

structure CreateIndex where
  unique : Bool
  concurrently : Bool
  ifNotExists : Bool
  name : Option Name
  schema : Option Name
  table : Name
  only : Bool
  method : Option Name
  keys : List IndexColumn
  includes : List Name
  nullsNotDistinct : Option Bool
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
