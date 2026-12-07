import SQLean.CollationDefinitionContract.Spec

namespace SQLean.SearchDefinitionContract
open Advanced
abbrev Result := BaseTypeContract.Result
abbrev need := BaseTypeContract.need
abbrev covered := BaseTypeContract.covered
abbrev Names := CollationDefinitionContract.Names

def profileName := "sqlean-pg16-create-text-search-v0.1"

structure OptionValue where
  key : Name
  value : String
  number : Bool
  deriving BEq, Repr, Inhabited

structure Row where
  oid : Nat
  schema : Name
  name : Name
  kind : SearchDefinitionKind
  owner : Option Name := none
  methods : List (Name × Nat) := []
  parent : Option Nat := none
  options : List OptionValue := []
  /-- Maps of token number, dictionary order, and dictionary OID from pg_ts_config_map. -/
  mapping : List (Nat × Nat × Nat) := []
  deriving BEq, Repr, Inhabited

structure State where
  names : Names
  closedNames : List Name
  closedFunctions : List Name
  functions : List BaseTypeContract.Routine
  rows : List Row
  /-- Usable files for the built-in simple dictionary, relative to tsearch_data. -/
  stopLists : List String
  /-- A loaded stock thesaurus sample with the registered subdictionary under this database encoding. -/
  thesauri : List (String × Nat)
  fresh : List Nat
  deriving BEq, Repr, Inhabited

def legal (s : State) : Bool :=
  s.names.legal && (s.rows.map (fun r => (r.kind,r.oid))).Nodup &&
  (s.rows.map fun r => (r.kind,r.schema,r.name)).Nodup &&
  s.rows.all (fun r => s.names.schemas.contains r.schema && (r.methods.map Prod.fst).Nodup &&
    r.oid > 0 && r.oid < 2^32) && (s.functions.map (·.oid)).Nodup &&
  s.functions.all (fun f => f.oid > 0 && s.names.schemas.contains f.schema) &&
  s.fresh.Nodup && s.fresh.all (fun id => 16384 ≤ id && id < 2^32 && !s.rows.any (·.oid == id))

def lookup (s : State) (k : SearchDefinitionKind) (p : List Name) : Result Row := do
  let (spaces,n) ← CollationDefinitionContract.lookupPath s.names p
  covered (s.closedNames.contains n) "complete named text search objects"
  let some r := spaces.findSome? fun ns => s.rows.find? (fun r => r.kind == k && r.schema == ns && r.name == n)
    | throw (.sql "42704")
  return r

def methodSignature (k : SearchDefinitionKind) : String → Option (List Nat × Nat)
  | "start" => if k == .parser then some ([2281,23],2281) else none
  | "gettoken" => if k == .parser then some ([2281,2281,2281],2281) else none
  | "end" => if k == .parser then some ([2281],2278) else none
  | "headline" => if k == .parser then some ([2281,2281,3615],2281) else none
  | "lextypes" => if k == .parser then some ([2281],2281) else none
  | "init" => if k == .template then some ([2281],2281) else none
  | "lexize" => if k == .template then some ([2281,2281,2281,2281],2281) else none
  | _ => none

def method (s : State) (k : SearchDefinitionKind) (o : DefinitionOption) : Result Nat := do
  let some (args,result) := methodSignature k o.name | throw (.sql "42601")
  let (spaces,n) ← CollationDefinitionContract.lookupPath s.names (← BaseTypeContract.qnames o)
  covered (s.closedFunctions.contains n) "complete support function overloads"
  let some p := spaces.findSome? fun ns => s.functions.find? (fun f => f.schema == ns && f.name == n && f.args == args)
    | throw (.sql "42883")
  covered (p.kind == "f") "ordinary support functions"
  need (p.result == result) "42P17"
  return p.oid

def methods (s : State) (k : SearchDefinitionKind) (opts : List DefinitionOption) : Result (List (Name × Nat)) := do
  let mut values := []
  for o in opts do
    values := (o.name,← method s k o) :: values
  let required := if k == .parser then ["start","gettoken","end","lextypes"] else ["lexize"]
  need (required.all (fun n => (values.lookup n).isSome)) "42P17"
  return (["start","gettoken","end","headline","lextypes","init","lexize"] : List String).filterMap
    (fun n => (values.lookup n).map (n,·))

def dictionaryOptions (s : State) (t : Row) (opts : List DefinitionOption) : Result (List OptionValue) := do
  if let some proc := t.methods.lookup "init" then
    let some init := s.functions.find? (·.oid == proc) | throw (.outside "template initialization function")
    covered (init.schema == "pg_catalog" && init.oid < 16384) "built-in dictionary initialization"
    if init.name == "dsimple_init" then
      for o in opts do
        if o.name == "accept" then let _ ← BaseTypeContract.asBoolean o
        else if o.name == "stopwords" then covered (s.stopLists.contains (← BaseTypeContract.text o)) "installed stopword file"
        else throw (.sql "22023")
      need ((opts.map (·.name)).Nodup) "22023"
    else if init.name == "thesaurus_init" then
      need (opts.all (fun o => ["dictfile","dictionary"].contains o.name) && (opts.map (·.name)).Nodup) "22023"
      let some file := opts.find? (·.name == "dictfile") | throw (.sql "22023")
      let some d := opts.find? (·.name == "dictionary") | throw (.sql "22023")
      let path ← BaseTypeContract.qnames d
      covered (path.all (fun n => !n.contains "." && n == n.toLower)) "simple subdictionary name"
      let dict ← lookup s .dictionary path
      covered (s.thesauri.contains ((← BaseTypeContract.text file),dict.oid)) "installed thesaurus rules compiled by the selected dictionary"
    else throw (.outside "dictionary initialization function")
  else need opts.isEmpty "42601"
  opts.mapM fun o => do
    return ⟨o.name,← BaseTypeContract.text o,o.value.any (· matches .numeric _)⟩

def content (s : State) (cmd : SearchDefinition) (r : Row) : Result Row := do
  match cmd.kind with
  | .parser | .template => return {r with methods := ← methods s cmd.kind cmd.options}
  | .dictionary =>
    let mut templ := none
    for o in cmd.options do
      if o.name == "template" then templ := some (← lookup s .template (← BaseTypeContract.qnames o))
    let some t := templ | throw (.sql "42P17")
    let os ← dictionaryOptions s t (cmd.options.filter (·.name != "template"))
    return {r with owner := some s.names.actor,parent := some t.oid,options := os}
  | .configuration =>
    let mut parser := none
    let mut source := none
    for o in cmd.options do
      if o.name == "parser" then parser := some (← lookup s .parser (← BaseTypeContract.qnames o))
      else if o.name == "copy" then source := some (← lookup s .configuration (← BaseTypeContract.qnames o))
      else throw (.sql "42601")
    need (parser.isNone || source.isNone) "42601"
    if let some old := source then return {r with owner := some s.names.actor,parent := old.parent,mapping := old.mapping}
    let some p := parser | throw (.sql "42P17")
    return {r with owner := some s.names.actor,parent := some p.oid}

def apply (s : State) (cmd : SearchDefinition) : Result State := do
  if [.parser,.template].contains cmd.kind then need s.names.superuser "42501"
  let (ns,n) ← CollationDefinitionContract.creation s.names cmd.name
  let entry ← content s cmd {oid := 0,schema := ns,name := n,kind := cmd.kind}
  covered (s.closedNames.contains n) "complete target text search namespace"
  need (!s.rows.any (fun r => r.kind == cmd.kind && r.schema == ns && r.name == n)) "23505"
  let oid :: rest := s.fresh | throw (.outside "fresh text search object OID")
  return {s with rows := s.rows ++ [{entry with oid}], fresh := rest}

structure Certificate (inventory : Option State) (cmd : SearchDefinition) where
  before : State
  supplied : inventory = some before
  input : legal before = true
  after : State
  step : apply before cmd = .ok after
  output : legal after = true

/-- A SQLSTATE from the normative transition excludes every successful certificate
for this exact input inventory and declaration. -/
theorem sqlstate_excludes_certificate (s : State) (cmd : SearchDefinition) (code : String)
    (failure : apply s cmd = .error (.sql code)) (c : Certificate (some s) cmd) : False := by
  have same : s = c.before := Option.some.inj c.supplied
  have step := same ▸ failure
  rw [c.step] at step
  contradiction

end SQLean.SearchDefinitionContract
