import SQLean.SyntaxBase

namespace SQLean

/-- Physical identity fields inherited by plain CREATE DATABASE from its template.
The actual collation version is the server library's value for that locale. -/
structure DatabaseLayout where
  encoding : String
  tablespace : Name
  provider : String
  collate : String
  ctype : String
  icuLocale : Option String
  icuRules : Option String
  collationVersion : Option String
  actualVersion : Option String
  deriving Repr, BEq, DecidableEq

structure DatabaseEntry where
  name : Name
  owner : Name
  isTemplate : Bool
  allowConnections : Bool
  connectionLimit : Int
  defaultAcl : Bool
  layout : DatabaseLayout
  /-- No other backends or prepared transactions are using the database. -/
  quiet : Bool
  /-- No replication slots, subscriptions or other external drop blockers. -/
  dropReady : Bool
  /-- The template's files, locale libraries, tablespace and encoding can be cloned. -/
  cloneReady : Bool
  deriving Repr, BEq, DecidableEq

structure DatabaseInventory where
  current : Name
  entries : List DatabaseEntry
  deriving Repr, BEq, DecidableEq

def DatabaseInventory.wellFormed (db : DatabaseInventory) (names roles : List Name) : Bool :=
  let listed := db.entries.map (·.name)
  listed.Nodup && listed.contains db.current && names.all listed.contains && listed.all names.contains &&
    db.entries.all (fun e => roles.contains e.owner && -1 ≤ e.connectionLimit && e.connectionLimit ≤ 2147483647)

def DatabaseInventory.renameRole (db : DatabaseInventory) (change : Name → Name) : DatabaseInventory :=
  {db with entries := db.entries.map (fun e => {e with owner := change e.owner})}

end SQLean
