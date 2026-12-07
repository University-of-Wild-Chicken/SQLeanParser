import SQLean.MembershipSyntax
import SQLean.RoleSettingSyntax

namespace SQLean.Advanced

inductive RoleAlias where
  | role | user | group
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RoleFlag where
  | superuser | createdb | createrole | inheritRole | login | replication | bypassrls
  deriving Repr, BEq, DecidableEq, Inhabited

def RoleFlag.all : List RoleFlag := [.superuser,.createdb,.createrole,.inheritRole,.login,.replication,.bypassrls]

def RoleFlag.label : RoleFlag → String
  | .superuser => "SUPERUSER" | .createdb => "CREATEDB" | .createrole => "CREATEROLE"
  | .inheritRole => "INHERIT" | .login => "LOGIN" | .replication => "REPLICATION" | .bypassrls => "BYPASSRLS"

abbrev RoleOptions := List (RoleFlag × Bool)

inductive OwnedEdit where
  | reassign (recipient : SchemaRole)
  | drop (cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure OwnedCommand where
  sources : List SchemaRole
  edit : OwnedEdit
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RoleMemberOption where
  | role | user | admin | inRole | inGroup
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RolePasswordStyle where
  | plain | encrypted | unencrypted
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RoleAttribute where
  | flag (name : RoleFlag) (enabled : Bool)
  | password (style : RolePasswordStyle) (value : Option String)
  | connectionLimit (limit : Int)
  | validUntil (value : String)
  | sysid (ignored : Nat)
  | members (kind : RoleMemberOption) (roles : List SchemaRole)
  | unknown (identifier : String)
  deriving Repr, BEq, Inhabited

inductive RoleEdit where
  | declaration (create : Bool) (target : SchemaRole) (options : List RoleAttribute)
  | dropList (targets : List SchemaRole) (ifExists : Bool)
  | renameSpec (fromRole toRole : SchemaRole)
  | settings (command : RoleSetting)
  | groupMembers (target : SchemaRole) (add : Bool) (members : List SchemaRole)
  | membership (command : MembershipCommand)
  | membershipList (command : MembershipList)
  | create (name : Name) (options : RoleOptions)
  | alter (target : SchemaRole) (options : RoleOptions)
  | rename (name newName : Name)
  | drop (name : Name) (ifExists : Bool)
  deriving Repr, BEq, Inhabited

structure RoleDDL where
  alias : RoleAlias
  edit : RoleEdit
  deriving Repr, BEq, Inhabited

end SQLean.Advanced
