import SQLean.SyntaxBase

namespace SQLean.Advanced

inductive TransactionStart where
  | begin | start
  deriving Repr, BEq, DecidableEq, Inhabited

inductive IsolationLevel where
  | readUncommitted | readCommitted | repeatableRead | serializable
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TransactionMode where
  | isolation (level : IsolationLevel)
  | readOnly (value : Bool)
  | deferrable (value : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TwoPhaseCommand where
  | prepare (gid : String)
  | finish (commit : Bool) (gid : String)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive TransactionStatement where
  | begin (form : TransactionStart) (modes : List TransactionMode)
  | commit (chain : Bool)
  | rollback (chain : Bool)
  | savepoint (name : Name)
  | release (name : Name)
  | rollbackTo (name : Name)
  deriving Repr, BEq, DecidableEq, Inhabited

def TransactionMode.sql : TransactionMode → String
  | .readOnly true => "READ ONLY" | .readOnly false => "READ WRITE"
  | .deferrable true => "DEFERRABLE" | .deferrable false => "NOT DEFERRABLE"
  | .isolation level => "ISOLATION LEVEL " ++ match level with
    | .readUncommitted => "READ UNCOMMITTED" | .readCommitted => "READ COMMITTED"
    | .repeatableRead => "REPEATABLE READ" | .serializable => "SERIALIZABLE"

end SQLean.Advanced
