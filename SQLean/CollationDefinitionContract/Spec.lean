import SQLean.BaseTypeContract.Spec

namespace SQLean.CollationDefinitionContract
open Advanced
abbrev Result := BaseTypeContract.Result
abbrev need := BaseTypeContract.need
abbrev covered := BaseTypeContract.covered

def profileName := "sqlean-pg16-create-collation-v0.1"

/-- Effective namespace privileges and ordered lookup path at the utility statement. -/
structure Names where
  database : Name
  actor : Name
  superuser : Bool
  schemas : List Name
  usable : List Name
  writable : List Name
  searchPath : List Name
  creationSchema : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

def Names.legal (s : Names) : Bool :=
  !s.database.isEmpty && !s.actor.isEmpty && s.schemas.Nodup && s.searchPath.Nodup &&
    (s.usable ++ s.writable ++ s.creationSchema.toList).all s.schemas.contains &&
    s.searchPath.all (fun ns => s.schemas.contains ns && (s.superuser || s.usable.contains ns))

def split (s : Names) : List Name → Result (Option Name × Name)
  | [n] => pure (none,n)
  | [ns,n] => pure (some ns,n)
  | [db,ns,n] => do need (db == s.database) "0A000"; return (some ns,n)
  | _ => throw (.sql "42601")

def creation (s : Names) (path : List Name) : Result (Name × Name) := do
  let (schema,n) ← split s path
  let some ns := schema <|> s.creationSchema | throw (.sql "3F000")
  need (s.schemas.contains ns) "3F000"
  covered (BaseTypeContract.exact ns && BaseTypeContract.exact n && !ns.startsWith "pg_temp") "regular persistent namespace and object name"
  need (s.superuser || s.writable.contains ns) "42501"
  return (ns,n)

def lookupPath (s : Names) (path : List Name) : Result (List Name × Name) := do
  let (schema,n) ← split s path
  if let some ns := schema then
    need (s.schemas.contains ns) "3F000"
    need (s.superuser || s.usable.contains ns) "42501"
    return ([ns],n)
  return (s.searchPath.filter (fun n => !n.startsWith "pg_temp"),n)

structure Locale where
  provider : String
  deterministic : Bool
  encoding : Option String
  collate : Option String
  ctype : Option String
  icu : Option String
  rules : Option String
  version : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

structure Row where
  oid : Nat
  schema : Name
  name : Name
  owner : Name
  locale : Locale
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Host-library observations restricted to the selected locale, independent of the target object name.
libc encoding compatibility precedes duplicate lookup, while locale loading follows it. -/
structure ProviderFact where
  provider : String
  collate : Option String
  ctype : Option String
  icu : Option String
  rules : Option String
  canonicalIcu : Option String
  actualVersion : Option String
  encodingCompatible : Bool
  loadError : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  names : Names
  encoding : String
  closedNames : List Name
  rows : List Row
  providers : List ProviderFact
  fresh : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def legal (s : State) : Bool :=
  s.names.legal && !s.encoding.isEmpty && (s.rows.map (·.oid)).Nodup &&
  (s.rows.map fun r => (r.schema,r.name,r.locale.encoding)).Nodup &&
  s.rows.all (fun r => r.oid > 0 && r.oid < 2^32 && s.names.schemas.contains r.schema && ["c","i","d"].contains r.locale.provider) &&
  s.fresh.Nodup && s.fresh.all (fun n => 16384 ≤ n && n < 2^32 && !s.rows.any (·.oid == n)) &&
  (s.providers.map fun p => (p.provider,p.collate,p.ctype,p.icu,p.rules)).Nodup &&
  s.providers.all (fun p => p.loadError.all (["22023","0A000","58000","XX000"].contains ·))

def key (opts : List DefinitionOption) (n : Name) := opts.find? (·.name == n)

def value (opts : List DefinitionOption) (n : Name) := (key opts n).mapM BaseTypeContract.text

def host (s : State) (l : Locale) : Result ProviderFact := do
  if l.provider == "c" && [some "C",some "POSIX"].contains l.collate && [some "C",some "POSIX"].contains l.ctype then
    return ⟨"c",l.collate,l.ctype,none,none,none,none,true,none⟩
  let some f := s.providers.find? (fun p => p.provider == l.provider && p.collate == l.collate &&
    p.ctype == l.ctype && p.icu == l.icu && p.rules == l.rules) | throw (.outside "host locale provider observation")
  return f

def copy (s : State) (path : List Name) : Result Locale := do
  let (spaces,n) ← lookupPath s.names path
  covered (s.closedNames.contains n) "complete source collation lookup"
  let some row := spaces.findSome? fun ns => [some s.encoding,none].findSome? fun enc =>
      s.rows.find? (fun r => r.schema == ns && r.name == n && r.locale.encoding == enc)
    | throw (.sql "42704")
  need (row.locale.provider != "d") "42P17"
  return {row.locale with version := none}

def options (s : State) (opts : List DefinitionOption) : Result Locale := do
  need (opts.all (fun o => ["from","locale","lc_collate","lc_ctype","provider","deterministic","rules","version"].contains o.name) &&
    (opts.map (·.name)).Nodup) "42601"
  need ((key opts "locale").isNone || ((key opts "lc_collate").isNone && (key opts "lc_ctype").isNone)) "42601"
  if let some o := key opts "from" then
    need (opts.length == 1) "42601"
    return ← copy s (← BaseTypeContract.qnames o)
  let providerName := ((← value opts "provider").getD "libc").toLower
  let det ← (key opts "deterministic").mapM BaseTypeContract.asBoolean
  let rules ← value opts "rules"
  let version ← value opts "version"
  need (["icu","libc"].contains providerName) "42P17"
  let icu := providerName == "icu"
  let loc ← value opts "locale"
  let lc ← value opts "lc_collate"
  let ct ← value opts "lc_ctype"
  let coll := lc <|> (if icu then none else loc)
  let ctype := ct <|> (if icu then none else loc)
  need (if icu then loc.isSome else coll.isSome && ctype.isSome) "42P17"
  need (det.getD true || icu) "0A000"
  need (rules.isNone || icu) "42P17"
  return ⟨if icu then "i" else "c",det.getD true,if icu then none else some s.encoding,
          coll,ctype,if icu then loc else none,rules,version⟩

def apply (s : State) (c : CreateCollation) : Result State := do
  let (ns,n) ← creation s.names c.name
  let l ← match c.source with | .copy path => copy s path | .options opts => options s opts
  let f ← host s l
  need f.encodingCompatible (if l.provider == "i" then "0A000" else "22023")
  covered (s.closedNames.contains n) "all target collation encodings"
  let shadow := if l.encoding.isNone then some s.encoding else none
  if s.rows.any (fun r => r.schema == ns && r.name == n && [l.encoding,shadow].contains r.locale.encoding) then
    need c.ifNotExists "42710"
    return s
  if let some err := f.loadError then throw (.sql err)
  let oid :: rest := s.fresh | throw (.outside "fresh pg_collation OID")
  let locale := {l with icu := if l.provider == "i" then f.canonicalIcu else none, version := l.version <|> f.actualVersion}
  return {s with rows := s.rows ++ [⟨oid,ns,n,s.names.actor,locale⟩], fresh := rest}

structure Certificate (inventory : Option State) (cmd : CreateCollation) where
  before : State
  supplied : inventory = some before
  input : legal before = true
  after : State
  step : apply before cmd = .ok after
  output : legal after = true

/-- A SQLSTATE from the normative transition excludes every successful certificate
for this exact input inventory and declaration. -/
theorem sqlstate_excludes_certificate (s : State) (cmd : CreateCollation) (code : String)
    (failure : apply s cmd = .error (.sql code)) (c : Certificate (some s) cmd) : False := by
  have same : s = c.before := Option.some.inj c.supplied
  have step := same ▸ failure
  rw [c.step] at step
  contradiction

end SQLean.CollationDefinitionContract
