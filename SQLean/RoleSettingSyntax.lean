import SQLean.CreateSchemaSyntax
import SQLean.GucSyntax

namespace SQLean.Advanced

inductive PersistentEdit where
  | set (name : Name) (value : Option String)
  | fromCurrent (name : Name)
  | reset (name : Name)
  | resetAll
  | configuration (command : GucCommand)
  deriving Repr, BEq, DecidableEq, Inhabited

structure RoleSetting where
  target : Option SchemaRole
  database : Option Name
  edit : PersistentEdit
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
