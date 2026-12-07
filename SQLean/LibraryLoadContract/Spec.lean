import SQLean.SelectContract.Profile

namespace SQLean.LibraryLoadContract
def profileName := "sqlean-pg16-load-v0.1"

/-- The loader resolves each spelling against the backend's dynamic library path,
installation directory and platform suffix. Aliases share one file identity. -/
structure Library where
  identity : String
  spellings : List String
  loadable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  superuser : Bool
  libraries : List Library
  absent : List String
  loaded : List String
  deriving Repr, BEq, DecidableEq, Inhabited

def nonempty (s : String) := !s.isEmpty && !s.contains (Char.ofNat 0)
def validMacro (name : String) := !name.startsWith "$" || !name.contains '/' || name.startsWith "$libdir/"

def legal (s : State) : Bool :=
  (s.libraries.map Library.identity).Nodup && s.libraries.all (fun l => nonempty l.identity && !l.spellings.isEmpty && l.spellings.all (fun n => nonempty n && validMacro n)) &&
  (s.libraries.flatMap Library.spellings ++ s.absent).Nodup && s.absent.all (fun n => nonempty n && validMacro n) &&
  s.loaded.Nodup && s.loaded.all (fun id => s.libraries.any (·.identity == id))

def allowed (s : State) (name : String) :=
  s.superuser || (name.startsWith "$libdir/plugins/" && !(name.drop 16).contains '/')

def result (s : State) (id : String) : State :=
  if s.loaded.contains id then s else {s with loaded := s.loaded ++ [id]}

structure Certificate (session : Option State) (filename : String) where
  before : State
  supplied : session = some before
  input : legal before = true
  permission : allowed before filename = true
  library : Library
  identified : before.libraries.find? (fun l => l.spellings.contains filename) = some library
  ready : library.identity ∈ before.loaded ∨ library.loadable = true
  after : State
  transition : after = result before library.identity
  output : legal after = true

end SQLean.LibraryLoadContract
