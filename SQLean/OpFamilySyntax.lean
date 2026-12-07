import SQLean.SyntaxBase
namespace SQLean.Advanced

structure OpMemberRef where
  schema : Option Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive OpFamilyItem (α : Type) where
  | search (number : Nat) (op : OpMemberRef) (types : Option (List α))
  | support (number : Nat) (types : Option (List α)) (fn : OpMemberRef) (args : List α)
  | storage (type : α)
  deriving Repr, BEq, DecidableEq, Inhabited

structure DropFamilyItem (α : Type) where
  isFunction : Bool
  number : Nat
  types : List α
  deriving Repr, BEq, DecidableEq, Inhabited

inductive OpFamilyAction (α : Type) where
  | createFamily
  | createClass (isDefault : Bool) (input : α) (family : Option OpMemberRef) (items : List (OpFamilyItem α))
  | add (items : List (OpFamilyItem α))
  | remove (items : List (DropFamilyItem α))
  | drop (isClass guarded cascade : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure OpFamilyDDL (α : Type) where
  object : OpMemberRef
  method : Name
  action : OpFamilyAction α
  deriving Repr, BEq, DecidableEq, Inhabited
end SQLean.Advanced
