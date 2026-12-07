import SQLean.TransactionSyntax

namespace SQLean.Advanced

inductive GucScope where
  | implicit | session | localScope
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ConfigValue where
  | text (value : String)
  | integer (value : Int)
  | numeric (spelling : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GucAssignment where
  | values (inputs : List ConfigValue) | defaultValue | fromCurrent
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ZoneIntervalField where
  | year | month | day | hour | minute | second
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GucZone where
  | value (v : ConfigValue)
  | defaultZone | localZone
  | interval (text : String) (precision : Option Nat)
      (range : Option (ZoneIntervalField × Option ZoneIntervalField)) (secondPrecision : Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GucSpecial where
  | timeZone (zone : GucZone)
  | catalog (database : String)
  | schema (name : String)
  | names (encoding : Option String)
  | role (name : String)
  | authorization (name : Option String)
  | xmlOption (document : Bool)
  | transaction (defaults : Bool) (modes : List TransactionMode)
  | snapshot (identifier : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GucCommand where
  | set (scope : GucScope) (name : String) (value : Option String)
  | reset (name : String)
  | show (name : String)
  | resetAll | showAll
  | assign (scope : GucScope) (path : List String) (input : GucAssignment)
  | readPath (showValue : Bool) (path : List String)
  | special (scope : GucScope) (form : GucSpecial)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SystemConfig where
  | set (path : List String) (values : Option (List ConfigValue))
  | reset (path : List String)
  | resetAll
  deriving Repr, BEq, DecidableEq, Inhabited

end SQLean.Advanced
