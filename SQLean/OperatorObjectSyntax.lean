import SQLean.OpFamilySyntax
namespace SQLean.Advanced

structure OperatorIdentity (α : Type) where
  ref : OpMemberRef
  left : Option α
  right : Option α
  deriving Repr, BEq, DecidableEq, Inhabited

structure AggregateIdentity (α : Type) where
  ref : OpMemberRef
  direct : List α
  ordered : Option (List α)
  deriving Repr, BEq, DecidableEq, Inhabited

structure EstimatorSetting where
  name : Name
  function : Option OpMemberRef
  deriving Repr, BEq, DecidableEq, Inhabited

inductive OperatorObjectDDL (α : Type) (β : Type := Empty) (γ : Type := Empty) (δ : Type := Empty) where
  | dropOperatorDefinitions (guarded cascade : Bool) (targets : List δ)
  | dropAggregateDefinitions (guarded cascade : Bool) (targets : List γ)
  | alterDefinition (command : β)
  | alter (target : OperatorIdentity α) (settings : List EstimatorSetting)
  | dropOperators (guarded cascade : Bool) (targets : List (OperatorIdentity α))
  | dropAggregates (guarded cascade : Bool) (targets : List (AggregateIdentity α))
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
