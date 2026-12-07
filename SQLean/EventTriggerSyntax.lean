import SQLean.SyntaxBase

namespace SQLean.Advanced

inductive EventEnable where | origin | replica | always | disabled
  deriving Repr, BEq, DecidableEq, Inhabited

structure EventFilter where
  name : Name
  values : List String
  deriving Repr, BEq, DecidableEq, Inhabited

inductive EventTriggerDDL where
  | create (name event : Name) (filters : List EventFilter) (function : List Name)
  | alter (name : Name) (mode : EventEnable)
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
