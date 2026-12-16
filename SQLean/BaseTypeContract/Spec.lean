import SQLean.AdvancedSyntax

namespace SQLean.BaseTypeContract
open Advanced

def profileName := "sqlean-pg16-base-types-v0.1"

structure Namespace where
  name : Name
  oid : Nat
  usable : Bool
  pinned : Bool
  deriving Repr, BEq, Inhabited

structure Routine where
  oid : Nat
  schema : Name
  name : Name
  args : List Nat
  result : Nat
  kind : Name
  deriving Repr, BEq, Inhabited

/-- pg_type columns used by shell completion, physical type creation, and SET. -/
structure TypeRow where
  oid : Nat
  schema : Name
  name : Name
  owner : Name
  kind : Name := "b"
  defined : Bool := true
  category : Name := "U"
  preferred : Bool := false
  delimiter : String := ","
  length : Int := -1
  byValue : Bool := false
  alignment : Name := "i"
  storage : Name := "p"
  input : Nat := 0
  output : Nat := 0
  receive : Nat := 0
  send : Nat := 0
  modIn : Nat := 0
  modOut : Nat := 0
  analyze : Nat := 0
  subscript : Nat := 0
  element : Nat := 0
  arrayOid : Nat := 0
  base : Nat := 0
  collation : Nat := 0
  defaultValue : Option String := none
  deriving Repr, BEq, Inhabited

structure State where
  database : Name
  actor : Name
  superuser : Bool
  owned : List Name
  namespaces : List Namespace
  creationSchema : Option Name
  searchPath : List Name
  closedTypes : List Name
  closedRoutines : List Name
  /-- Complete domain children and generated arrays of the registered root types. -/
  descendants : List Nat
  /-- Unallocated pg_type OIDs reserved by the transaction, in allocation order. -/
  freshOids : List Nat
  types : List TypeRow
  routines : List Routine
  pinnedRoutines : List Nat
  pinnedTypes : List Nat
  deriving Repr, BEq, Inhabited

def exact (s : Name) := !s.isEmpty && s.utf8ByteSize ≤ 63 && !s.toList.contains '\x00'

def legal (s : State) : Bool :=
  exact s.actor && exact s.database && (s.namespaces.map (·.name)).Nodup && (s.namespaces.map (·.oid)).Nodup &&
  s.namespaces.all (fun n => n.oid > 0 && exact n.name) &&
  s.searchPath.Nodup && s.searchPath.all (fun n => s.namespaces.any fun ns => ns.name == n && ns.usable) &&
  s.creationSchema.all (fun n => s.namespaces.any fun ns => ns.name == n) &&
  s.closedTypes.all exact && s.closedRoutines.all exact &&
  (s.types.map (·.oid)).Nodup && (s.types.map fun t => (t.schema,t.name)).Nodup &&
  s.types.all (fun t => t.oid > 0 && exact t.name && exact t.owner && s.namespaces.any (·.name == t.schema)) &&
  (s.routines.map (·.oid)).Nodup && (s.routines.map fun p => (p.schema,p.name,p.args)).Nodup &&
  s.routines.all (fun p => p.oid > 0 && exact p.name && s.namespaces.any (·.name == p.schema)) &&
  s.freshOids.Nodup && s.freshOids.all (fun oid => oid ≥ 16384 && oid < 2^32 && !s.types.any (·.oid == oid))

inductive Issue where | sql (code : String) | outside (condition : String) deriving Repr, BEq
abbrev Result := Except Issue

def need (p : Bool) (code : String) : Result Unit := unless p do throw (.sql code)
def covered (p : Bool) (detail : String) : Result Unit := unless p do throw (.outside detail)

private def names (s : State) : List Name → Result (Option Name × Name)
  | [n] => pure (none,n)
  | [ns,n] => pure (some ns,n)
  | [db,ns,n] => do need (db == s.database) "0A000"; return (some ns,n)
  | _ => throw (.sql "42601")

def resolveSpace (s : State) (ns : Name) (lookup : Bool) : Result Namespace := do
  covered (ns != "pg_temp" && !ns.startsWith "pg_temp_") "temporary type namespace"
  let some space := s.namespaces.find? (·.name == ns) | throw (.sql "3F000")
  if lookup then need (s.superuser || space.usable) "42501"
  return space

def creation (s : State) (target : List Name) : Result (Namespace × Name) := do
  need s.superuser "42501"
  let (schema,n) ← names s target
  let some ns := schema <|> s.creationSchema | throw (.sql "3F000")
  let found ← resolveSpace s ns false
  covered (s.closedTypes.contains n) "closed target type name"
  return (found,n)

private def search (s : State) (parts : List Name) : Result (List Name × Name) := do
  let (ns,n) ← names s parts
  if let some schema := ns then
    let space ← resolveSpace s schema true
    return ([space.name],n)
  return (s.searchPath,n)

def lookupType (s : State) (parts : List Name) : Result TypeRow := do
  let (path,n) ← search s parts
  covered (s.closedTypes.contains n) "closed type name on the search path"
  let some t := path.findSome? fun nsp => s.types.find? fun t => t.schema == nsp && t.name == n
    | throw (.sql "42704")
  need t.defined "42704"
  return t

def existing (s : State) (ns n : Name) := s.types.find? (fun x => x.schema == ns && x.name == n)

def shell (s : State) (oid : Nat) (ns n : Name) : TypeRow :=
  {oid, schema := ns, name := n, owner := s.actor, kind := "p", defined := false, category := "P",
   length := 4, byValue := true, input := 2398, output := 2399}

def companion (t : TypeRow) (oid : Nat) (name : Name) : TypeRow :=
  {oid, schema := t.schema, name, owner := t.owner, category := "A", delimiter := t.delimiter,
   alignment := if t.alignment == "d" then "d" else "i", storage := "x", input := 750, output := 751,
   receive := 2400, send := 2401, modIn := t.modIn, modOut := t.modOut, analyze := 3816,
   subscript := 6179, element := t.oid, collation := t.collation}

def arrayName (s : State) (ns n : Name) : Result Name := do
  let mut candidate := "_" ++ n
  for pass in [:s.types.length + 1] do
    covered (exact candidate && s.closedTypes.contains candidate) "complete untruncated companion name"
    if (existing s ns candidate).isNone then return candidate
    candidate := "_" ++ n ++ "_" ++ toString (pass + 1)
  throw (.outside "companion name inventory")

def valueText : DefinitionValue → Result String
  | .name parts => pure (String.intercalate "." parts)
  | .keyword "integer" | .keyword "int" => pure "pg_catalog.int4"
  | .keyword "smallint" => pure "pg_catalog.int2"
  | .keyword "bigint" => pure "pg_catalog.int8"
  | .keyword "boolean" => pure "pg_catalog.bool"
  | .keyword "real" => pure "pg_catalog.float4"
  | .keyword "decimal" | .keyword "dec" | .keyword "numeric" => pure "pg_catalog.numeric"
  | .keyword "varchar" => pure "pg_catalog.varchar"
  | .keyword "bit" => pure "pg_catalog.bit"
  | .keyword "time" => pure "pg_catalog.time"
  | .keyword "timestamp" => pure "pg_catalog.timestamp"
  | .keyword "interval" => pure "pg_catalog.interval"
  | .keyword "char" | .keyword "character" => pure "pg_catalog.bpchar"
  | .keyword k | .numeric k | .string k => pure k
  | .noneKeyword => pure "none"
  | .operator .. => throw (.outside "operator-valued type parameter")
  | .typed _ => throw (.outside "modified type definition parameter")

def text (o : DefinitionOption) : Result String := do
  let some v := o.value | throw (.sql "42601")
  valueText v

def asBoolean (o : DefinitionOption) : Result Bool := do
  if o.value.isNone then return true
  match (← text o).toLower with
  | "1" | "0" => do
    need (o.value.any (· matches .numeric _)) "42601"
    return (← text o) == "1"
  | "true" | "on" => pure true
  | "false" | "off" => pure false
  | _ => throw (.sql "42601")

def asNames (v : DefinitionValue) : Result (List Name) := match v with
  | .name ns => pure ns
  | .keyword k => do return (← valueText (.keyword k)).splitOn "."
  | .string s => pure [s]
  | .noneKeyword => pure ["none"]
  | _ => throw (.outside "qualified type or support function name")

def qnames (o : DefinitionOption) : Result (List Name) := do
  let some v := o.value | throw (.sql "42601")
  asNames v

def slotSignatures (k : Name) (oid : Nat) : List (List Nat) × Nat :=
  match k with
  | "input" => ([[2275],[2275,26,23]],oid)
  | "output" => ([[oid]],2275)
  | "receive" => ([[2281],[2281,26,23]],oid)
  | "send" => ([[oid]],17)
  | "typmod_in" => ([[1263]],23)
  | "typmod_out" => ([[23]],2275)
  | "analyze" => ([[2281]],16)
  | _ => ([[2281]],2281)

def lookupProc (s : State) (o : DefinitionOption) (oid : Nat) : Result Nat := do
  let (path,n) ← search s (← qnames o)
  covered (s.closedRoutines.contains n) "complete visible support-function overloads"
  let (sigs,result) := slotSignatures o.name oid
  let matches_ := sigs.filterMap fun sig => path.findSome? fun ns =>
    s.routines.find? fun p => p.schema == ns && p.name == n && p.args == sig
  let [p] := matches_ | throw (.sql (if matches_.isEmpty then "42883" else "42725"))
  covered (p.kind == "f") "ordinary scalar support functions"
  need (p.result == result) "42P17"
  return p.oid

def setFunction (t : TypeRow) (k : String) (oid : Nat) : TypeRow :=
  match k with
  | "input" => {t with input := oid}
  | "output" => {t with output := oid}
  | "receive" => {t with receive := oid}
  | "send" => {t with send := oid}
  | "typmod_in" => {t with modIn := oid}
  | "typmod_out" => {t with modOut := oid}
  | "analyze" => {t with analyze := oid}
  | _ => {t with subscript := oid}

def storage (value : String) : Result String := match value.toLower with
  | "plain" => pure "p" | "main" => pure "m" | "extended" => pure "x" | "external" => pure "e"
  | _ => throw (.sql "22023")

def alignment (value : String) : Result String := match value.toLower with
  | "double" | "float8" | "pg_catalog.float8" => pure "d"
  | "int4" | "pg_catalog.int4" => pure "i"
  | "int2" | "pg_catalog.int2" => pure "s"
  | "char" | "pg_catalog.bpchar" => pure "c"
  | _ => throw (.sql "22023")

def layoutValid (t : TypeRow) : Bool :=
  (t.length > 0 || t.length == -1 || t.length == -2) &&
  (if t.byValue then ([(1,"c"),(2,"s"),(4,"i"),(8,"d")] : List (Int × String)).contains (t.length,t.alignment)
   else (t.length != -1 || ["i","d"].contains t.alignment) && (t.length != -2 || t.alignment == "c")) &&
  (t.storage == "p" || t.length == -1)

def functions := ["input","output","receive","send","typmod_in","typmod_out","analyze","subscript"]
def recognized := functions ++ ["like","internallength","category","preferred","delimiter","element",
  "default","passedbyvalue","alignment","storage","collatable"]

def define (s : State) (old : TypeRow) (opts : List DefinitionOption) : Result TypeRow := do
  let opts := opts.map fun o => if o.name == "analyse" then {o with name := "analyze"} else o
  let options := opts.filter fun o => recognized.contains o.name
  need (options.map (·.name)).Nodup "42601"
  let get := fun k => options.find? (·.name == k)
  let mut t : TypeRow := {oid := old.oid, schema := old.schema, name := old.name, owner := s.actor}
  if let some o := get "like" then
    let b ← lookupType s (← qnames o)
    t := {t with length := b.length, byValue := b.byValue, alignment := b.alignment, storage := b.storage}
  if let some o := get "internallength" then
    let v ← text o
    if v.toLower == "variable" then t := {t with length := -1}
    else if let some i := v.toInt? then
      covered (i ≥ -32768 && i ≤ 32767 && (o.value.any (· matches .numeric _))) "machine int16 length"
      t := {t with length := i}
    else throw (.outside "type length parameter form")
  if let some o := get "category" then
    let some c := (← text o).toList.head? | throw (.sql "22023")
    need (c.toNat ≥ 32 && c.toNat ≤ 126) "22023"
    t := {t with category := String.singleton c}
  if let some o := get "preferred" then t := {t with preferred := ← asBoolean o}
  if let some o := get "delimiter" then
    let some c := (← text o).toList.head? | throw (.outside "zero byte delimiter")
    covered (c.toNat ≤ 127) "single-byte UTF8 delimiter"
    t := {t with delimiter := String.singleton c}
  if let some o := get "element" then
    let b ← lookupType s (← qnames o)
    need (b.kind != "p") "42804"
    t := {t with element := b.oid}
  if let some o := get "default" then t := {t with defaultValue := some (← text o)}
  if let some o := get "passedbyvalue" then t := {t with byValue := ← asBoolean o}
  if let some o := get "alignment" then t := {t with alignment := ← alignment (← text o)}
  if let some o := get "storage" then t := {t with storage := ← storage (← text o)}
  if let some o := get "collatable" then t := {t with collation := if ← asBoolean o then 100 else 0}
  need ((get "input").isSome && (get "output").isSome) "42P17"
  need ((get "typmod_in").isSome || (get "typmod_out").isNone) "42P17"
  for k in functions do
    if let some o := get k then t := setFunction t k (← lookupProc s o t.oid)
  if t.subscript == 0 && t.element != 0 then
    need (t.length > 0 && !t.byValue && s.types.any (fun x => x.oid == t.element && x.length > 0)) "22023"
    t := {t with subscript := 6180}
  need (layoutValid t) "42P17"
  -- TypeCreate compares the shell owner OID to the proposed owner, even for a superuser.
  need (old.owner == s.actor) "42501"
  return t

def supportSetting (name : Name) :=
  ["receive","send","typmod_in","typmod_out","analyze","subscript"].contains name

def settingStep (s : State) (old : TypeRow) (acc : TypeRow × Bool) (o : DefinitionOption) :
    Result (TypeRow × Bool) := do
  if o.name == "storage" then
    need (o.value != some .noneKeyword) "42601"
    let v ← storage (← text o)
    need (v == "p" || old.length == -1) "42P17"
    need (v != "p" || old.storage == "p") "42P17"
    return ({acc.1 with storage := v}, acc.2 || (v != "p" && old.storage == "p"))
  if supportSetting o.name then
    let oid ← if o.value == some .noneKeyword then pure 0 else lookupProc s o old.oid
    return (setFunction acc.1 o.name oid, true)
  throw (.sql "42601")

def settings (s : State) (old : TypeRow) (opts : List DefinitionOption) : Result TypeRow := do
  let (t,requiresSuper) ← opts.foldlM (settingStep s old) (old,false)
  need (s.superuser || (!requiresSuper && (old.owner == s.actor || s.owned.contains old.owner))) "42501"
  need (old.kind == "b" && !(old.subscript == 6179 && old.element != 0)) "42809"
  covered (!s.pinnedTypes.contains old.oid) "unmodified PostgreSQL builtin types"
  return t

def rewrite (s : State) (t : TypeRow) : State :=
  {s with types := s.types.map fun x => if x.oid == t.oid then t else x}

private def domainsUnder (types : List TypeRow) (root : Nat) : List Nat :=
  (List.range types.length).foldl (fun ids _ =>
    ids ++ (types.filter (fun t => t.kind == "d" && ids.contains t.base && !ids.contains t.oid)).map (·.oid)) [root]

/-- PostgreSQL's recursive ALTER TYPE copies storage, send and analyze into
domains. Only typmod functions propagate to the base's companion array. -/
def propagate (s : State) (old changed : TypeRow) (opts : List DefinitionOption) : Result State := do
  covered (s.descendants.contains old.oid) "complete base type array and domain descendants"
  let keys := opts.map (·.name)
  let domains := (domainsUnder s.types old.oid).tail
  if old.arrayOid != 0 then covered (s.types.any (·.oid == old.arrayOid)) "registered companion array"
  return {s with types := s.types.map fun t =>
    if t.oid == old.oid then changed
    else if t.oid == old.arrayOid then
      {t with modIn := if keys.contains "typmod_in" then changed.modIn else t.modIn,
              modOut := if keys.contains "typmod_out" then changed.modOut else t.modOut}
    else if domains.contains t.oid then
      {t with storage := if keys.contains "storage" then changed.storage else t.storage,
              send := if keys.contains "send" then changed.send else t.send,
              analyze := if keys.contains "analyze" then changed.analyze else t.analyze}
    else t}

def occupied (s : State) (ns n : Name) (shellOnly : Bool) : Result (Option TypeRow) := do
  let t := existing s ns n
  if let some old := t then
    covered (!(s.types.any (·.arrayOid == old.oid))) "relocation of a pre-existing implicit array"
    need (!old.defined && !shellOnly) "42710"
  else if !shellOnly then throw (.sql "42710")
  return t

def allocate (s : State) : Result (Nat × State) := do
  let oid :: rest := s.freshOids | throw (.outside "fresh transaction-local type OID")
  return (oid,{s with freshOids := rest})

/-- All catalog changes for shell creation, shell completion (stable base OID),
and recursive property replacement are separate derivations. -/
inductive Transition (s : State) : BaseTypeDDL → State → Prop where
  | shell (target : creation s path = .ok (ns,n)) (fresh : occupied s ns.name n true = .ok none)
      (alloc : allocate s = .ok (oid,next)) :
      Transition s ⟨path,.shell⟩ {next with types := next.types ++ [shell s oid ns.name n]}
  | define (target : creation s path = .ok (ns,n)) (found : occupied s ns.name n false = .ok (some prior))
      (definition : define s prior opts = .ok base) (name : arrayName s ns.name n = .ok a)
      (alloc : allocate s = .ok (oid,next)) :
      Transition s ⟨path,.define opts⟩
        {next with types := (rewrite next {base with arrayOid := oid}).types ++ [companion base oid a]}
  | settings (found : lookupType s path = .ok prior) (checked : settings s prior opts = .ok changed)
      (propagation : propagate s prior changed opts = .ok after) : Transition s ⟨path,.settings opts⟩ after

structure Dependency where
  dependent : Nat
  referencedClass : String
  referenced : Nat
  kind : String
  deriving Repr, BEq, Inhabited

/-- Project normal and internal pg_depend edges for these columns. pg_shdepend,
extension ownership and default/check expressions are outside this projection. -/
def dependencies (s : State) (t : TypeRow) : List Dependency := Id.run do
  let linked := s.types.any (·.arrayOid == t.oid)
  let refs := [t.input,t.output,t.receive,t.send,t.modIn,t.modOut,t.analyze,t.subscript].eraseDups
  let procs := (refs.filter fun n => n != 0 && !s.pinnedRoutines.contains n).map
    (fun oid => Dependency.mk t.oid "pg_proc" oid "n")
  let ns := s.namespaces.find? (·.name == t.schema)
  let spaces := (ns.filter fun space => !space.pinned && !linked).toList.map (fun x => Dependency.mk t.oid "pg_namespace" x.oid "n")
  let elems := if t.element != 0 && !s.pinnedTypes.contains t.element then
    [Dependency.mk t.oid "pg_type" t.element (if linked then "i" else "n")] else []
  let bases := if t.base != 0 && !s.pinnedTypes.contains t.base then [Dependency.mk t.oid "pg_type" t.base "n"] else []
  return spaces ++ procs ++ elems ++ bases

structure Certificate (input : Option State) (c : BaseTypeDDL) where
  before : State
  supplied : input = some before
  beforeValid : legal before = true
  after : State
  transition : Transition before c after
  afterValid : legal after = true

def storageCommand (c : TypeDefinition) : Option BaseTypeDDL := match c.action with
  | .storage setting => some ⟨c.schema.toList ++ [c.name],.settings [⟨"storage",some (.name [setting])⟩]⟩
  | _ => none

end SQLean.BaseTypeContract
