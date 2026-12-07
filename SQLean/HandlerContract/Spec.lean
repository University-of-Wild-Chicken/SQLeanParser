import SQLean.ConversionContract.Spec
import SQLean.PostgresEncoding
namespace SQLean.HandlerContract
open Advanced

def profileName := "sqlean-pg16-handler-ddl-v0.1"

structure Language where
  name : Name
  owner : Name
  trusted : Bool
  procedural : Bool
  call : Nat
  inlineFn : Nat
  validator : Nat
  acl : Option (List String)
  deriving Repr, BEq, Inhabited

structure AccessMethod where
  name : Name
  table : Bool
  handler : Nat
  deriving Repr, BEq, Inhabited

structure Conversion where
  schema : Name
  name : Name
  owner : Name
  source : Nat
  target : Nat
  handler : Nat
  preferred : Bool
  deriving Repr, BEq, Inhabited

structure State where
  actor : Name
  superuser : Bool
  database : Name
  searchPath : List Name
  creationSchema : Name
  createSchemas : List Name
  closedFunctions : List Name
  functions : List ConversionContract.Proc
  languages : List Language
  methods : List AccessMethod
  conversions : List Conversion
  deriving Repr, BEq, Inhabited

def legal (s : State) : Bool :=
  !s.actor.isEmpty && !s.database.isEmpty && s.searchPath.Nodup && s.searchPath.contains s.creationSchema &&
  s.closedFunctions.Nodup && (s.functions.map (fun f => (f.schema,f.name,f.args))).Nodup &&
  (s.functions.map (·.oid)).Nodup && s.functions.all (fun f => f.oid > 0 && s.closedFunctions.contains f.name) &&
  (s.languages.map (·.name)).Nodup && (s.methods.map (·.name)).Nodup &&
  (s.conversions.map (fun c => (c.schema,c.name))).Nodup &&
  ((s.conversions.filter (·.preferred)).map (fun c => (c.schema,c.source,c.target))).Nodup

inductive Error where | privilege | missingFunction | kind | definition | duplicate | encoding | scope deriving Repr

def lookup (s : State) (r : ConstraintRef) (args : List Nat) : Except Error ConversionContract.Proc := do
  unless s.closedFunctions.contains r.name && r.database.all (· == s.database) && r.schema.all s.searchPath.contains do throw .scope
  let path := r.schema.map List.singleton |>.getD s.searchPath
  let some p := path.findSome? (fun ns => s.functions.find? fun f => f.schema == ns && f.name == r.name && f.args == args)
    | throw .missingFunction
  unless p.kind == "f" && !p.setResult do throw .scope
  return p

def edit (s : State) : HandlerDDL → Except Error State
  | .language replace trusted n call inlineFn validator => do
    unless s.superuser do throw .privilege
    let p ← lookup s call []
    unless p.result == 2280 do throw .kind
    let i ← inlineFn.mapM (fun f => lookup s f [2281])
    let v ← validator.mapM (fun f => lookup s f [26])
    let old := s.languages.find? (·.name == n)
    if old.isSome && !replace then throw .duplicate
    let row : Language := ⟨n,(old.map (·.owner)).getD s.actor,trusted,true,p.oid,
      (i.map (·.oid)).getD 0,(v.map (·.oid)).getD 0,old.bind (·.acl)⟩
    return {s with languages := (s.languages.filter (·.name != n)) ++ [row]}
  | .accessMethod table n handler => do
    unless s.superuser do throw .privilege
    if s.methods.any (·.name == n) then throw .duplicate
    let p ← lookup s handler [2281]
    unless p.result == (if table then 269 else 325) do throw .kind
    return {s with methods := s.methods ++ [⟨n,table,p.oid⟩]}
  | .conversion preferred r src dst handler => do
    let ns := r.schema.getD s.creationSchema
    unless r.database.all (· == s.database) && s.searchPath.contains ns do throw .scope
    unless s.createSchemas.contains ns do throw .privilege
    let some (a,_) := PostgresEncoding.resolve src | throw .encoding
    let some (b,_) := PostgresEncoding.resolve dst | throw .encoding
    if a == 0 || b == 0 then throw .definition
    let p ← lookup s handler [23,23,2275,2281,23,16]
    unless p.result == 23 do throw .definition
    unless p.executable do throw .privilege
    -- Stock catalog conversions register the input/output pair of their built-in
    -- converter. User-supplied handlers require execution of an empty-input probe.
    unless p.pinned && p.schema == "pg_catalog" && PostgresEncoding.builtinConversions.contains (p.oid,a,b) do throw .scope
    if s.conversions.any (fun c => c.schema == ns && (c.name == r.name ||
        (preferred && c.preferred && c.source == a && c.target == b))) then throw .duplicate
    return {s with conversions := s.conversions ++ [⟨ns,r.name,s.actor,a,b,p.oid,preferred⟩]}

structure Certificate (state : Option State) (cmd : HandlerDDL) where
  before : State
  after : State
  supplied : state = some before
  input : legal before = true
  applied : edit before cmd = .ok after
  output : legal after = true
end SQLean.HandlerContract
