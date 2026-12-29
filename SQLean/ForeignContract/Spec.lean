import SQLean.SelectContract.Spec

namespace SQLean.ForeignContract
open Advanced

def profileName := "sqlean-pg16-foreign-catalog-v0.1"
abbrev Options := List (Name × String)

structure Wrapper where
  name : Name
  owner : Name
  handler : Option (List Name)
  validator : Option (List Name)
  options : Options
  usage : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Server where
  name : Name
  owner : Name
  wrapper : Name
  kind : Option String
  version : Option String
  options : Options
  usage : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Mapping where
  role : Option Name
  server : Name
  options : Options
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  actor : Name
  sessionUser : Name
  roles : List Name
  superuser : Bool
  wrappers : List Wrapper
  servers : List Server
  mappings : List Mapping
  deriving Repr, BEq, DecidableEq, Inhabited

def clean (s : String) := !s.toList.contains '\u0000'
def idOK (n : Name) := clean n && !n.isEmpty && n.utf8ByteSize < 64
def optionsOK (o : Options) := (o.map Prod.fst).Nodup && o.all (fun (n,v) => idOK n && !n.toList.contains '=' && clean v)

def wellFormed (s : State) : Bool :=
  s.roles.Nodup && s.roles.all idOK && s.roles.contains s.actor && s.roles.contains s.sessionUser &&
  !s.roles.contains "public" && (s.wrappers.map Wrapper.name).Nodup && (s.servers.map Server.name).Nodup &&
  (s.mappings.map (fun m => (m.role,m.server))).Nodup &&
  s.wrappers.all (fun w => idOK w.name && s.roles.contains w.owner && optionsOK w.options &&
    [w.handler,w.validator].all (·.all (fun ns => !ns.isEmpty && ns.all idOK))) &&
  s.servers.all (fun v => idOK v.name && s.roles.contains v.owner && s.wrappers.any (·.name == v.wrapper) &&
    v.version.all clean && v.kind.all clean && optionsOK v.options) &&
  s.mappings.all (fun m => m.role.all s.roles.contains && s.servers.any (·.name == m.server) && optionsOK m.options)

inductive Error where | missing | duplicate | permission | conflict | validator | function | encoding
  deriving Repr, BEq, DecidableEq

def edit (options : Options) : ForeignOption → Except Error Options
  | .add k v | .explicitAdd k v => if options.any (·.1 == k) then .error .duplicate else .ok (options ++ [(k,v)])
  | .set k v => if options.any (·.1 == k) then .ok (options.map (fun x => if x.1 == k then (k,v) else x)) else .error .missing
  | .drop k => if options.any (·.1 == k) then .ok (options.filter (·.1 != k)) else .error .missing

def applyOptions (checked : Bool) (old : Options) (changes : List ForeignOption) : Except Error Options := do
  let opts ← changes.foldlM edit old
  unless optionsOK opts do throw .encoding
  unless checked do throw .validator
  return opts

def lookup {α} (o : Option α) : Except Error α := match o with | none => .error .missing | some v => .ok v

def bindRole (s : State) : SchemaRole → Except Error (Option Name)
  | .publicRole => .ok none
  | .currentRole | .currentUser => .ok (some s.actor)
  | .sessionUser => .ok (some s.sessionUser)
  | .named n => if s.roles.contains n then .ok (some n) else .error .missing

def permitted (s : State) (server : Server) (r : Option Name) :=
  s.superuser || s.actor == server.owner || (r == some s.actor && server.usage)

def wrapperTarget (s : State) (create : Bool) (n : Name) : Except Error Wrapper := do
  unless s.superuser do throw .permission
  let existing := s.wrappers.find? (·.name == n)
  if existing.isSome && create then throw .duplicate
  if create then return Wrapper.mk n s.actor none none [] true
  lookup existing

def installWrapper (s : State) (create : Bool) (w : Wrapper)
    (h v : Option (List Name)) (validatorChanged : Bool) (ops : List ForeignOption) :
    Except Error State := do
  let opts ← if create || !ops.isEmpty || validatorChanged then applyOptions v.isNone w.options ops else pure w.options
  let next := {w with handler := h, validator := v, options := opts}
  return {s with wrappers := if create then s.wrappers ++ [next] else s.wrappers.map (fun old => if old.name == w.name then next else old)}

/-- A duplicate is rejected on reaching the second clause. A preceding
named function must be looked up before a later duplicate can be diagnosed. -/
def unnamed : List Bool → List ForeignFunction → Except Error Unit
  | _,[] => .ok ()
  | seen,f::fs =>
    if seen.contains f.validator then .error .conflict
    else if f.function.isSome then .error .function
    else unnamed (f.validator::seen) fs

def wrapper (s : State) (create : Bool) (n : Name) (fs : List ForeignFunction) (ops : List ForeignOption) : Except Error State := do
  let w ← wrapperTarget s create n
  unnamed [] fs
  let h := if fs.any (!·.validator) then none else w.handler
  let v := if fs.any (·.validator) then none else w.validator
  installWrapper s create w h v (fs.any (·.validator)) ops

def transition (s : State) : ForeignDDL → Except Error State
  | .wrapper create n fs options => wrapper s create n fs options
  | .serverCreate n skip k v fdw options => do
    if s.servers.any (·.name == n) then if skip then return s else throw .duplicate
    let w ← lookup (s.wrappers.find? (·.name == fdw))
    -- Even an owner can revoke its own ordinary USAGE privilege.
    unless s.superuser || w.usage do throw .permission
    let opts ← applyOptions w.validator.isNone [] options
    return {s with servers := s.servers ++ [⟨n,s.actor,fdw,k,v,opts,true⟩]}
  | .serverAlter n ver options => do
    let old ← lookup (s.servers.find? (·.name == n))
    unless s.superuser || s.actor == old.owner do throw .permission
    let w ← lookup (s.wrappers.find? (·.name == old.wrapper))
    let opts ← if options.isEmpty then pure old.options else applyOptions w.validator.isNone old.options options
    let next := {old with version := ver.getD old.version, options := opts}
    return {s with servers := s.servers.map (fun x => if x.name == n then next else x)}
  | .mappingCreate user n skip options => do
    let r ← bindRole s user
    let srv ← lookup (s.servers.find? (·.name == n))
    unless permitted s srv r do throw .permission
    if s.mappings.any (fun m => m.server == n && m.role == r) then if skip then return s else throw .duplicate
    let w ← lookup (s.wrappers.find? (·.name == srv.wrapper))
    let opts ← applyOptions w.validator.isNone [] options
    return {s with mappings := s.mappings ++ [⟨r,n,opts⟩]}
  | .mappingAlter user n options => do
    let r ← bindRole s user
    let srv ← lookup (s.servers.find? (·.name == n))
    let old ← lookup (s.mappings.find? (fun m => m.server == n && m.role == r))
    unless permitted s srv r do throw .permission
    let w ← lookup (s.wrappers.find? (·.name == srv.wrapper))
    let opts ← applyOptions w.validator.isNone old.options options
    return {s with mappings := s.mappings.map (fun m => if m.server == n && m.role == r then {m with options := opts} else m)}
  | .mappingDrop user n skip => do
    let r ← match bindRole s user with
      | .ok r => pure r
      | .error _ => if skip then return s else throw .missing
    let some srv := s.servers.find? (·.name == n) | if skip then return s else throw .missing
    unless s.mappings.any (fun m => m.server == n && m.role == r) do if skip then return s else throw .missing
    unless permitted s srv r do throw .permission
    return {s with mappings := s.mappings.filter (fun m => !(m.server == n && m.role == r))}

structure Certificate (state : Option State) (cmd : ForeignDDL) where
  before : State
  after : State
  supplied : state = some before
  input : wellFormed before = true
  step : transition before cmd = .ok after
  output : wellFormed after = true

end SQLean.ForeignContract
