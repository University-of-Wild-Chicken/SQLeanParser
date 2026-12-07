import SQLean.CreateSchemaSyntax

namespace SQLean.Advanced

inductive MembershipFlag where
  | admin | inheritRole | setRole
  deriving Repr, BEq, DecidableEq, Inhabited

def MembershipFlag.label : MembershipFlag → String
  | .admin => "ADMIN" | .inheritRole => "INHERIT" | .setRole => "SET"

inductive MembershipEdit where
  | grant (options : List (MembershipFlag × Bool))
  | revoke (flag : Option MembershipFlag) (cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure MembershipCommand where
  role : Name
  member : SchemaRole
  grantor : Option SchemaRole
  edit : MembershipEdit
  deriving Repr, BEq, DecidableEq, Inhabited

structure MembershipTarget where
  name : Name
  columns : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive MembershipOptions where
  | grant (options : List (Name × Bool))
  | revoke (flag : Option Name) (cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

def MembershipFlag.ofName : Name → Option MembershipFlag
  | "admin" => some .admin | "inherit" => some .inheritRole | "set" => some .setRole | _ => none

def MembershipOptions.resolve : MembershipOptions → Option MembershipEdit
  | .grant opts => return .grant (← opts.mapM fun (n,v) => return (← MembershipFlag.ofName n,v))
  | .revoke f cascade => return .revoke (← f.mapM MembershipFlag.ofName) cascade

structure MembershipList where
  targets : List MembershipTarget
  members : List SchemaRole
  grantor : Option SchemaRole
  options : MembershipOptions
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
