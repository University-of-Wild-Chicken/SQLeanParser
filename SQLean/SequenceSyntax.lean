import SQLean.SyntaxBase

namespace SQLean.Advanced

inductive TablePersistence where
  | permanent | temporary | unlogged
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SequenceType where
  | smallint | integer | bigint
  deriving Repr, BEq, DecidableEq, Inhabited

def SequenceType.sql : SequenceType → String
  | .smallint => "smallint" | .integer => "integer" | .bigint => "bigint"

structure SequenceName where
  schema : Option Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure SequenceColumn where
  table : SequenceName
  column : Name
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SequenceNumberKind where
  | increment | min | max | start | restart | cache
  deriving Repr, BEq, DecidableEq, Inhabited

def SequenceNumberKind.sql : SequenceNumberKind → String
  | .increment => "INCREMENT BY" | .min => "MINVALUE" | .max => "MAXVALUE"
  | .start => "START WITH" | .restart => "RESTART WITH" | .cache => "CACHE"

inductive SequenceOption where
  | asType (type : SequenceType) | increment (n : Int)
  | minimum (n : Option Int) | maximum (n : Option Int)
  | start (n : Int) | restart (n : Option Int)
  | cache (n : Int) | cycle (enabled : Bool)
  | owned (column : Option SequenceColumn)
  | numericLiteral (kind : SequenceNumberKind) (literal : String)
  | asNamed (names : List Name)
  | asInterval (precision : Option Nat)
  | ownedName (names : List Name)
  | logged (enabled : Bool)
  | sequenceName (names : List Name)
  deriving Repr, BEq, DecidableEq, Inhabited

structure SequenceDDL where
  create : Bool
  conditional : Bool
  target : SequenceName
  options : List SequenceOption
  persistence : TablePersistence := .permanent
  deriving Repr, BEq, DecidableEq, Inhabited

def SequenceDDL.sql (cmd : SequenceDDL) : String := Id.run do
  let quote := fun (s : String) => "\"" ++ s.replace "\"" "\"\"" ++ "\""
  let ref := fun (q : SequenceName) => String.intercalate "." ((q.schema.toList ++ [q.name]).map quote)
  let head := if cmd.create then match cmd.persistence with
    | .permanent => "CREATE SEQUENCE " | .temporary => "CREATE TEMPORARY SEQUENCE " | .unlogged => "CREATE UNLOGGED SEQUENCE "
    else "ALTER SEQUENCE "
  let cond := if cmd.conditional then (if cmd.create then "IF NOT EXISTS " else "IF EXISTS ") else ""
  let opts := cmd.options.map fun o => " " ++ match o with
    | .numericLiteral k v => k.sql ++ " " ++ v
    | .asInterval p => "AS INTERVAL" ++ (p.map (fun n => "(" ++ toString n ++ ")")).getD ""
    | .asNamed ns => "AS " ++ String.intercalate "." (ns.map quote)
    | .ownedName ns => "OWNED BY " ++ String.intercalate "." (ns.map quote)
    | .sequenceName ns => "SEQUENCE NAME " ++ String.intercalate "." (ns.map quote)
    | .logged on => if on then "LOGGED" else "UNLOGGED"
    | .asType t => "AS " ++ t.sql | .increment n => "INCREMENT BY " ++ toString n
    | .minimum none => "NO MINVALUE" | .minimum (some n) => "MINVALUE " ++ toString n
    | .maximum none => "NO MAXVALUE" | .maximum (some n) => "MAXVALUE " ++ toString n
    | .start n => "START WITH " ++ toString n | .restart n => "RESTART" ++ (n.map (fun v => " WITH " ++ toString v)).getD ""
    | .cache n => "CACHE " ++ toString n | .cycle on => if on then "CYCLE" else "NO CYCLE"
    | .owned c => "OWNED BY " ++ (c.map (fun v => ref v.table ++ "." ++ quote v.column)).getD "NONE"
  return head ++ cond ++ ref cmd.target ++ String.join opts

end SQLean.Advanced
