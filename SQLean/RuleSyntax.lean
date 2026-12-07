import SQLean.SyntaxBase
namespace SQLean.Advanced

inductive RuleEvent where | select | insert | update | delete deriving Repr, BEq, DecidableEq, Inhabited
def RuleEvent.sql : RuleEvent → String
  | .select => "SELECT" | .insert => "INSERT" | .update => "UPDATE" | .delete => "DELETE"

inductive RuleAction (body written : Type) where
  | statement (cmd : body)
  | mutation (cmd : written)
  | notify (channel : Name) (payload : Option String)
  deriving Repr, BEq, Inhabited

structure RuleDefinition (rel expr body written : Type) where
  replace : Bool
  name : Name
  event : RuleEvent
  relation : rel
  predicate : Option expr
  instead : Bool
  actions : List (RuleAction body written)
  deriving Repr, BEq, Inhabited

end SQLean.Advanced
