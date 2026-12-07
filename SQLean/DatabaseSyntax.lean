import SQLean.RoleSettingSyntax

namespace SQLean.Advanced

inductive DatabaseArgument where
  | text (s : String) | numeric (spelling : String) | defaultValue
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DatabaseOption where
  | argument (name : Name) (value : DatabaseArgument)
  | owner (role : SchemaRole) | template (name : Name)
  | connectionLimit (n : Int) | allowConnections (b : Bool) | isTemplate (b : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive DatabaseEdit where
  | create (options : List DatabaseOption)
  | alter (options : List DatabaseOption)
  | move (tablespace : Name) | refreshVersion
  | settings (edit : PersistentEdit)
  | rename (newName : Name)
  | owner (role : SchemaRole)
  | drop (ifExists force : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure DatabaseDDL where
  name : Name
  edit : DatabaseEdit
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
