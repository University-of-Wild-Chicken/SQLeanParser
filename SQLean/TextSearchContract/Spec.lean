import SQLean.AdvancedSyntax

namespace SQLean.TextSearchContract
open Advanced

def profileName := "sqlean-pg16-text-search-ddl-v0.1"

abbrev Id := Name × Name
inductive Template where | simple | synonym | noOptions | other deriving Repr, BEq, Inhabited
structure Dictionary where
  id : Id
  owned : Bool
  template : Template
  options : List (Name × MaintenanceValue)
  deriving Repr, BEq, Inhabited
structure Configuration where
  id : Id
  owned : Bool
  tokens : List Name
  mappings : List (Name × List Id)
  deriving Repr, BEq, Inhabited
structure State where
  database : Name
  namespaces : List Name
  searchPath : List Name
  dictionaries : List Dictionary
  configurations : List Configuration
  stopLists : List String
  synonymFiles : List String
  deriving Repr, BEq, Inhabited

def legal (s : State) : Bool :=
  let ds := s.dictionaries.map Dictionary.id
  let cs := s.configurations.map Configuration.id
  !s.database.isEmpty && s.namespaces.Nodup && s.searchPath.Nodup && s.searchPath.all s.namespaces.contains &&
    ds.Nodup && cs.Nodup && (ds ++ cs).all (fun n => s.namespaces.contains n.1 && !n.2.isEmpty) &&
    s.dictionaries.all (fun d => (d.options.map Prod.fst).Nodup && d.options.all (fun x => x.2 != .omitted)) && s.configurations.all fun c =>
      c.tokens.Nodup && (c.mappings.map Prod.fst).Nodup && c.mappings.all (fun (t,ls) =>
        c.tokens.contains t && !ls.isEmpty && ls.all ds.contains)

inductive Error where | missing | namespace | denied | token | mapped | value | syntax | scope deriving Repr

def resolve (s : State) (ids : List Id) (r : ConstraintRef) : Except Error Id := do
  unless r.database.all (· == s.database) do throw .scope
  if let some ns := r.schema then
    unless s.namespaces.contains ns do throw .namespace
  let path := r.schema.map (fun n => [n]) |>.getD s.searchPath
  let some ns := path.find? (fun n => ids.contains (n,r.name)) | throw .missing
  return (ns,r.name)

private def asString : MaintenanceValue → Option String
  | .omitted => none | .integer n => some (toString n) | .numeric s | .text s => some s

/-- Integer syntax is significant for PostgreSQL Boolean dictionary options. -/
private def isBoolean : MaintenanceValue → Bool
  | .integer i => i == 0 || i == 1
  | .text s => ["true","false","on","off"].contains s.toLower
  | _ => false

def changeOptions (s : State) (d : Dictionary) (changes : List (Name × MaintenanceValue)) :
    Except Error (List (Name × MaintenanceValue)) := do
  let opts := changes.foldl (fun xs (k,v) => xs.filter (fun x => x.1 != k) ++
    (if v == .omitted then [] else [(k,v)])) d.options
  match d.template with
  | .other => throw .scope
  | .noOptions => unless opts.isEmpty do throw .syntax
  | .simple | .synonym =>
    let syn := d.template == .synonym
    if syn && (opts.lookup "synonyms").isNone then throw .value
    for (k,v) in opts do
      if k == (if syn then "casesensitive" else "accept") then
        unless isBoolean v do throw .syntax
      else if k == (if syn then "synonyms" else "stopwords") then
        unless (asString v).any (if syn then s.synonymFiles.contains else s.stopLists.contains) do throw .scope
      else throw .value
  return opts

def changeMapping (s : State) (c : Configuration) (edit : MappingEdit) : Except Error (List (Name × List Id)) := do
  let requested := match edit with | .assign _ ts _ | .replace ts _ _ | .drop _ ts => ts.eraseDups
  unless requested.all c.tokens.contains do throw .token
  let dict := resolve s (s.dictionaries.map Dictionary.id)
  let rest := c.mappings.filter (fun p => !requested.contains p.1)
  match edit with
  | .assign override _ refs =>
    let ids ← refs.mapM dict
    if !override && requested.any (fun n => (c.mappings.lookup n).isSome) then throw .mapped
    return rest ++ requested.map (fun t => (t,ids))
  | .drop skip _ =>
    if !skip && requested.any (fun n => (c.mappings.lookup n).isNone) then throw .missing
    return rest
  | .replace _ before after =>
    let a ← dict before
    let b ← dict after
    return c.mappings.map fun (t,ls) => (t, if requested.isEmpty || requested.contains t then
      ls.map (fun d => if d == a then b else d) else ls)

inductive Step (s : State) : TextSearchEdit → State → Prop where
  | dictionary (lookup : resolve s (s.dictionaries.map Dictionary.id) r = .ok d.id)
      (member : d ∈ s.dictionaries) (owned : d.owned = true) (applied : changeOptions s d changes = .ok opts) :
      Step s (.dictionary r changes) {s with dictionaries := s.dictionaries.map fun x =>
        if x.id == d.id then {d with options := opts} else x}
  | configuration (lookup : resolve s (s.configurations.map Configuration.id) r = .ok c.id)
      (member : c ∈ s.configurations) (owned : c.owned = true) (applied : changeMapping s c cmd = .ok ms) :
      Step s (.configuration r cmd) {s with configurations := s.configurations.map fun x =>
        if x.id == c.id then {c with mappings := ms} else x}

structure Certificate (state : Option State) (cmd : TextSearchEdit) where
  before : State
  after : State
  supplied : state = some before
  input : legal before = true
  valid : Step before cmd after
  output : legal after = true

end SQLean.TextSearchContract
