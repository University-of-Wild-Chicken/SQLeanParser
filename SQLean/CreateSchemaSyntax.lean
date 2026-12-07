import SQLean.SyntaxBase

namespace SQLean.Advanced

inductive SchemaRole where
  | named (name : Name)
  | currentRole | currentUser | sessionUser | publicRole
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SchemaTarget where
  | named (name : Name) (authorization : Option SchemaRole)
  | authorization (role : SchemaRole)
  deriving Repr, BEq, DecidableEq, Inhabited

structure CreateSchema where
  ifNotExists : Bool
  target : SchemaTarget
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
