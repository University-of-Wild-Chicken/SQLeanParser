import SQLean.SelectContract.Spec
import SQLean.ReplicationContract.Declaration

/-! Database-local publication definitions and disconnected subscription changes.
The publication relation inventory distinguishes permanent independent tables,
their physical field order and generated columns. Operations that require
publisher I/O, worker synchronization or inheritance expansion remain outside. -/
namespace SQLean.ReplicationContract
open Advanced

def profileName := "sqlean-pg16-logical-replication-v0.1"

structure RelId where
  schema : Name
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited
structure Column where
  name : Name
  boolean : Bool
  filterSafe : Bool
  generated : Bool
  xml : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited
structure Relation where
  id : RelId
  owned : Bool
  simplePermanent : Bool
  columns : List Column
  deriving Repr, BEq, DecidableEq, Inhabited
structure Member where
  table : RelId
  columns : List Name
  predicate : Option PublicationFilter
  deriving Repr, BEq, DecidableEq, Inhabited
structure Publication where
  name : Name
  owner : Name
  allTables : Bool
  insert : Bool := true
  update : Bool := true
  delete : Bool := true
  truncate : Bool := true
  viaRoot : Bool := false
  members : List Member := []
  schemas : List Name := []
  deriving Repr, BEq, DecidableEq, Inhabited
structure WalPositions where
  skip : Nat
  origin : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Local options recorded for a disconnected subscription. The two-phase
state starts pending when requested. Activation is a worker transition. -/
structure LocalOptions where
  origin : String := "any"
  streaming : String := "off"
  twoPhase : String := "disabled"
  disableOnError : Bool := false
  runAsOwner : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

structure Subscription where
  name : Name
  owner : Name
  connection : String
  publications : List Name
  slotName : Option Name
  enabled : Bool := false
  binary : Bool := false
  syncing : Bool := false
  passwordRequired : Bool := true
  wal : Option WalPositions := none
  localOptions : Option LocalOptions := none
  deriving Repr, BEq, DecidableEq, Inhabited
structure State where
  actor : Name
  superuser : Bool
  databaseCreate : Bool
  mayCreateSubscription : Bool
  ownedRoles : List Name
  database : Name
  schemas : List Name
  usableSchemas : List Name
  searchPath : List Name
  currentSchema : Option Name
  relations : List Relation
  publications : List Publication
  subscriptions : List Subscription
  deriving Repr, BEq, DecidableEq, Inhabited

def nameOK (n : Name) := !n.isEmpty && !n.toList.contains '\u0000' && n.utf8ByteSize ≤ 63
private def namesOK (ns : List Name) := ns.all nameOK && decide ns.Nodup
def owns (s : State) (n : Name) := s.superuser || s.ownedRoles.contains n

private def word (v : String) :=
  !v.isEmpty && v.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')

def connOK (v : String) := v.isEmpty || (v.startsWith "dbname=" && word (v.drop 7).toString)

private def hostToken (s : String) : Bool :=
  nameOK s && s.toList.all fun c => c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-' || c == '.')

/-- libpq replaces earlier host options with the last one. Accept simple
unquoted repeated hosts only after validating each assignment. The public
plan retains the option class, never the address. -/
def connectionEndpoint? (c : String) : Option (Option String × Option Nat) := do
  if c.isEmpty then return (none,none)
  if c.contains ' ' then
    let entries := c.splitOn " "
    guard (entries.length ≤ 16 && entries.all fun entry =>
      match entry.splitOn "=" with
      | ["host",v] => hostToken v
      | _ => false)
    return (some "host",none)
  let [key,v] := c.splitOn "=" | none
  guard (nameOK v)
  match key with
  | "port" =>
    guard (v.length ≤ 5 && v.toList.all Char.isDigit)
    let p ← v.toNat?
    guard (0 < p && p ≤ 65535)
    return (some key,some p)
  | "dbname" | "host" =>
    guard (hostToken v)
    return (some key,none)
  | "requiressl" =>
    guard (v == "0" || v == "1")
    return (some key,none)
  | _ => none

/-- A disconnected subscription stores the original text. For endpoint
options only the simple host and port forms are included. Parsing them
does not try to resolve a host, open a socket or create a slot. -/
def disconnectedConnOK (v : String) : Bool :=
  connOK v || (connectionEndpoint? v).any (fun (k,_) => k == some "host" || k == some "port") ||
    match v.splitOn " password=" with
    | [db,value] => !db.isEmpty && connOK db && word value
    | _ => false

def wellFormed (s : State) : Bool :=
  nameOK s.actor && nameOK s.database && namesOK s.ownedRoles && s.ownedRoles.contains s.actor &&
  namesOK s.schemas && namesOK s.usableSchemas && s.usableSchemas.all s.schemas.contains &&
  namesOK s.searchPath && s.searchPath.all s.usableSchemas.contains && s.currentSchema.all s.searchPath.contains &&
  decide (s.relations.map (·.id)).Nodup && s.relations.all (fun r => s.schemas.contains r.id.schema &&
    nameOK r.id.name && namesOK (r.columns.map (·.name)) && r.columns.all (fun c => !(c.boolean && c.xml == some true))) &&
  namesOK (s.publications.map (·.name)) && s.publications.all (fun p => nameOK p.owner &&
    namesOK p.schemas && p.schemas.all s.schemas.contains && decide (p.members.map (·.table)).Nodup &&
    (!p.allTables || (p.schemas.isEmpty && p.members.isEmpty)) &&
    p.members.all (fun m => (s.relations.find? (·.id == m.table)).any (fun r =>
      r.simplePermanent && namesOK m.columns && m.columns.all (fun n => r.columns.any (fun c => c.name == n && !c.generated))) &&
      (m.columns.isEmpty || p.schemas.isEmpty))) &&
  namesOK (s.subscriptions.map (·.name)) && s.subscriptions.all (fun sub => nameOK sub.owner &&
    (connOK sub.connection || (!sub.enabled && disconnectedConnOK sub.connection)) &&
    namesOK sub.publications && !sub.publications.isEmpty && sub.slotName.all nameOK &&
    sub.localOptions.all (fun o => ["any","none"].contains o.origin.toLower &&
      ["on","off","parallel"].contains o.streaming && ["disabled","pending","enabled"].contains o.twoPhase) &&
    (!sub.enabled || sub.slotName.isSome) && sub.wal.all (fun w => w.skip < 2^64 && w.origin < 2^64))

inductive Error where
  | invalid (sqlstate : String)
  | outside (reason : String)
  deriving Repr, BEq
abbrev Result := Except Error
private def bad {α : Type} (code : String) : Result α := .error (.invalid code)
private def gap {α : Type} (reason : String) : Result α := .error (.outside reason)

private def optionBool (o : ReplicationOption) : Result Bool :=
  match Declaration.boolean o with
  | some v => .ok v
  | none => bad "42601"

private def allowedOptions (names : List Name) (os : List ReplicationOption) : Result Unit := do
  unless os.all (fun o => !o.integer || o.value.any (fun v => v.toNat?.any (fun n => toString n == v))) do gap "Malformed integer option"
  unless (os.map (·.name)).Nodup do bad "42601"
  unless os.all (fun o => names.contains o.name) do gap "This replication option needs additional rules"

private def publishOptions (p : Publication) (opts : List ReplicationOption) : Result Publication := do
  allowedOptions ["publish","publish_via_partition_root"] opts
  opts.foldlM (init := p) fun old o => do
    if o.name == "publish_via_partition_root" then return {old with viaRoot := ← optionBool o}
    let some v := o.value | bad "42601"
    -- Quoted identifier-list items have different case folding.
    if v.contains '"' then gap "Quoted publish action lists require identifier-list decoding"
    -- PostgreSQL scanner_isspace also includes a form feed.
    let unquoted := v.replace "\u000c" " "
    let xs := if unquoted.trimAscii.isEmpty then [] else (unquoted.splitOn ",").map (·.trimAscii.toString.toLower)
    unless xs.all (["insert","update","delete","truncate"].contains ·) do bad "42601"
    return {old with
      insert := xs.contains "insert"
      update := xs.contains "update"
      delete := xs.contains "delete"
      truncate := xs.contains "truncate"}

private def relation (s : State) (r : TruncateTarget) : Result Relation := do
  if r.database.any (· != s.database) then bad "0A000"
  let rel ← match r.schema with
    | some ns => do
      unless s.schemas.contains ns do bad "3F000"
      unless s.superuser || s.usableSchemas.contains ns do bad "42501"
      pure (s.relations.find? (·.id == ⟨ns,r.name⟩))
    | none => pure (s.searchPath.findSome? fun ns => s.relations.find? (·.id == ⟨ns,r.name⟩))
  let some t := rel | bad "42P01"
  unless t.simplePermanent do gap "Partition, inheritance and nonpermanent relation membership requires a different catalog"
  return t

private def filterForm : Advanced.Expr → Option PublicationFilter
  | .pgScalar (.xml (.existsPath ..)) [.literal (.text path), .column none n none] => some (.xmlExists n path)
  | .pgScalar (.document neg) [.column none n none] => some (.xmlDocument n neg)
  | .column none n none => some (.flag n false)
  | .unary .not (.column none n none) => some (.flag n true)
  | .isNull (.column none n none) neg => some (.nullTest n neg)
  | _ => none

private def resolveMembers (s : State) (action : ReplicationMembershipEdit) (objects : List PublicationObject) :
    Result (List Member × List Name) := do
  let mut members := []
  let mut schemas := []
  for obj in objects do
    match obj with
    | .invalidContinuation .. => bad "42601"
    | .schema opt =>
      unless s.superuser do bad "42501"
      let some n := opt.orElse (fun _ => s.currentSchema) | gap "CURRENT_SCHEMA requires a creation namespace"
      unless s.schemas.contains n do bad "3F000"
      if n.startsWith "pg_" || n == "information_schema" then gap "System schema publication membership"
      unless schemas.contains n do schemas := schemas ++ [n]
    | .table t cols w =>
      if action == .drop && (!cols.isEmpty || w.isSome) then bad "42601"
      let r ← relation s t
      unless action == .drop || s.superuser || r.owned do bad "42501"
      unless cols.Nodup do bad "42710"
      for n in cols do
        let some c := r.columns.find? (·.name == n) | bad "42703"
        if c.generated then bad "42P10"
      let form ← w.mapM fun e => match filterForm e with
        | some f => pure f | none => gap "This typed row-filter expression needs further publication-specific validity rules"
      if let some predicate := form then
        let n := match predicate with | .flag n _ | .nullTest n _ | .xmlExists n _ | .xmlDocument n _ => n
        let some c := r.columns.find? (·.name == n) | bad "42703"
        unless c.filterSafe && !c.generated do gap "Row filters require eligible built-in attribute types and collations without generated expressions"
        match predicate with
        | .xmlExists .. | .xmlDocument .. =>
          match c.xml with
          | some true => pure ()
          | none => gap "The XML publication predicate requires the column's type OID"
          | some false => if predicate matches .xmlExists .. then bad "42883" else bad "42804"
        | .flag .. => unless c.boolean do gap "A row filter flag requires a Boolean column"
        | .nullTest .. => pure ()
      let m : Member := ⟨r.id,(r.columns.map (·.name)).filter cols.contains,form⟩
      if let some previous := members.find? (fun (old : Member) => old.table == r.id) then
        if !previous.columns.isEmpty || previous.predicate.isSome || !cols.isEmpty || w.isSome then
          gap "Repeated table membership with a column list or row filter"
      else members := members ++ [m]
  return (members,schemas)

private def membership (s : State) (p : Publication) (a : ReplicationMembershipEdit) (objs : List PublicationObject) : Result Publication := do
  -- PostgreSQL resolves explicit schema names before the FOR ALL TABLES
  -- exclusion. Table lookup follows that exclusion.
  if p.allTables && s.superuser then
    for obj in objs do
      if let .schema (some ns) := obj then
        unless s.schemas.contains ns do bad "3F000"
  if p.allTables then bad "55000"
  if objs.isEmpty then gap "A membership change requires at least one object"
  let (ms,ns) ← resolveMembers s a objs
  let names := ms.map (·.table)
  let old := p.members.map (·.table)
  let next ← match a with
    | .set => pure {p with members := ms, schemas := ns}
    | .add => do
      if names.any old.contains || ns.any p.schemas.contains then bad "42710"
      pure {p with members := p.members ++ ms, schemas := p.schemas ++ ns}
    | .drop => do
      unless names.all old.contains && ns.all p.schemas.contains do bad "42704"
      pure {p with members := p.members.filter (fun m => !names.contains m.table),
                   schemas := p.schemas.filter (!ns.contains ·)}
  if !next.schemas.isEmpty && next.members.any (fun m => !m.columns.isEmpty) then bad "22023"
  return next

private def publicationLookup (s : State) (n : Name) : Result Publication := do
  let some p := s.publications.find? (·.name == n) | bad "42704"
  unless owns s p.owner do bad "42501"
  return p

private def publication (s : State) (n : Name) (change : Publication → Result Publication) : Result State := do
  let next ← change (← publicationLookup s n)
  return {s with publications := s.publications.map fun v => if v.name == n then next else v}

private def slot (v : String) : Result (Option Name) := do
  if v == "none" then return none
  if nameOK v && v.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_') then return some v
  bad "42602"

private def selectOpt (os : List ReplicationOption) (n : Name) (d : Bool) : Result Bool :=
  match os.find? (·.name == n) with | some o => optionBool o | none => .ok d

private def valuesOK (ns : List Name) : Result Unit := do
  unless !ns.isEmpty && ns.all nameOK do gap "Publication names exceed the checked identifier bounds"
  unless ns.Nodup do bad "42710"

private def extraNames := ["streaming","two_phase","origin","disable_on_error","password_required","run_as_owner"]

/-- Preserve the original projection for snapshots without the extra
fields. For additional CREATE options, only handle a disconnected subscription
with no other option error that could precede the checked values. -/
private def localOptions (os : List ReplicationOption) : Result (Option LocalOptions × Bool) := do
  if !os.any (fun o => extraNames.contains o.name) then return (none,true)
  unless decide (os.map (·.name)).Nodup && os.all (fun o => extraNames.contains o.name ||
      (o.name == "connect" && o.value == some "false") ||
      (o.name == "slot_name" && o.value == some "none")) do
    gap "Mixed subscription options need ordered error resolution"
  let mut opts : LocalOptions := {}
  let mut passwordRequired := true
  for o in os do
    match o.name with
    | "origin" =>
      let some v := o.value | bad "42601"
      unless ["any","none"].contains v.toLower do bad "22023"
      opts := {opts with origin := v}
    | "streaming" =>
      if o.value.map String.toLower == some "parallel" then
        opts := {opts with streaming := "parallel"}
      else
        let enabled ← optionBool o
        opts := {opts with streaming := if enabled then "on" else "off"}
    | "two_phase" => opts := {opts with twoPhase := if (← optionBool o) then "pending" else "disabled"}
    | "disable_on_error" => opts := {opts with disableOnError := ← optionBool o}
    | "run_as_owner" => opts := {opts with runAsOwner := ← optionBool o}
    | "password_required" => passwordRequired ← optionBool o
    | _ => pure ()
  return (some opts,passwordRequired)

/-- In the absence of connect=false both enabled and create_slot default
to true. slot_name=NONE requires both to be explicitly disabled. Preserve
the publisher boundary when both are false. -/
def slotConflict (os : List ReplicationOption) : Bool :=
  decide (os.map (·.name)).Nodup &&
  os.all (fun o => !o.integer && match o.name with
    | "slot_name" => o.value == some "none"
    | "enabled" | "create_slot" => o.value.all (fun v => ["true","false"].contains v.toLower)
    | _ => false) &&
  os.any (·.name == "slot_name") &&
  ["enabled","create_slot"].any (fun key =>
    !(os.any (fun o => o.name == key && o.value.map String.toLower == some "false")))

private def subscriptionAuthority (s : State) : Result Unit := do
  unless s.superuser || (s.mayCreateSubscription && s.databaseCreate) do bad "42501"
  unless s.superuser do gap "Nonsuperuser subscription connection password validation"

private def createSubscription (s : State) (n c : String) (pubs : List Name) (os : List ReplicationOption) : Result State := do
  subscriptionAuthority s
  let (extra,passwordRequired) ← localOptions os
  allowedOptions (["connect","enabled","create_slot","copy_data","slot_name","binary"] ++ extraNames) os
  if slotConflict os then bad "42601"
  if (← selectOpt os "connect" true) then gap "Creating this subscription requires a publisher connection"
  if (← selectOpt os "enabled" false) || (← selectOpt os "create_slot" false) || (← selectOpt os "copy_data" false) then bad "42601"
  -- parse_subscription_options precedes the duplicate publication check.
  let binary ← selectOpt os "binary" false
  unless disconnectedConnOK c do gap "Unsupported local libpq connection string syntax"
  valuesOK pubs
  if s.subscriptions.any (·.name == n) then bad "42710"
  let sn ← match os.find? (·.name == "slot_name") with
    | none => pure (some n)
    | some o => match o.value with | none => bad "42601" | some v => slot v
  let sub : Subscription := {name := n, owner := s.actor, connection := c, publications := pubs, slotName := sn, wal := some ⟨0,0⟩,
                                binary, passwordRequired, localOptions := extra}
  return {s with subscriptions := s.subscriptions ++ [sub]}

private def subscriptionLookup (s : State) (n : Name) : Result Subscription := do
  let some sub := s.subscriptions.find? (·.name == n) | bad "42704"
  unless owns s sub.owner && (sub.passwordRequired || s.superuser) do bad "42501"
  unless s.superuser do gap "Nonsuperuser subscription changes require additional connection privilege metadata"
  return sub

private def subscription (s : State) (n : Name) (change : Subscription → Result Subscription) : Result State := do
  let next ← change (← subscriptionLookup s n)
  return {s with subscriptions := s.subscriptions.map fun v => if v.name == n then next else v}

private def hexWord? (word : String) : Option Nat := do
  guard (!word.isEmpty && word.length ≤ 8)
  word.toList.foldlM (init := 0) fun n c => do
    let d ← ("0123456789abcdef".toList).findIdx? (· == c.toLower)
    return n * 16 + d

def parseLSN? (s : String) : Option Nat := do
  let [hi,lo] := s.splitOn "/" | none
  return (← hexWord? hi) * 2^32 + (← hexWord? lo)

private def skipOptions (os : List ReplicationOption) : Result Nat := do
  let mut result := none
  for o in os do
    unless o.name == "lsn" do bad "42601"
    let some value := o.value | bad "42601"
    if result.isSome then bad "42601"
    if value == "none" then result := some 0 else
      let some n := parseLSN? value | bad "22P02"
      if n == 0 then bad "22023"
      result := some n
  match result with | none => bad "42601" | some n => return n

private def subMembers (sub : Subscription) (a : ReplicationMembershipEdit) (pubs : List Name) (os : List ReplicationOption) : Result Subscription := do
  allowedOptions ["refresh","copy_data"] os
  let refresh ← selectOpt os "refresh" true
  let _ ← selectOpt os "copy_data" false
  valuesOK pubs
  let ns ← match a with
    | .set => pure pubs
    | .add => do
      if pubs.any sub.publications.contains then bad "42710"
      pure (sub.publications ++ pubs)
    | .drop => do
      unless pubs.all sub.publications.contains do bad "42P17"
      let kept := sub.publications.filter (!pubs.contains ·)
      if kept.isEmpty then bad "42P17"
      pure kept
  if refresh then
    if !sub.enabled then bad "55000"
    gap "Refreshing requires publisher state"
  return {sub with publications := ns}

private def publicationAuthority (s : State) (n : Name) (allTables : Bool) : Result Unit := do
  unless nameOK n do gap "Publication name length"
  unless s.superuser || s.databaseCreate do bad "42501"
  if s.publications.any (·.name == n) then bad "42710"
  if allTables && !s.superuser then bad "42501"

private def catalogTransition (s : State) : ReplicationDDL → Result State
  | .publicationCreate n allTables objs os => do
    publicationAuthority s n allTables
    if allTables && !objs.isEmpty then gap "FOR ALL TABLES cannot include explicit objects"
    let p ← publishOptions {name := n, owner := s.actor, allTables} os
    -- ObjectsInPublicationToOids resolves every schema before OpenTableList.
    let isSchema := fun (o : PublicationObject) => o matches .schema _
    let ordered := objs.filter isSchema ++ objs.filter (fun o => !isSchema o)
    let p ← if objs.isEmpty then pure p else membership s p .set ordered
    return {s with publications := s.publications ++ [p]}
  | .publicationOptions n os => publication s n (publishOptions · os)
  | .publicationMembers n a objs => publication s n (membership s · a objs)
  | .subscriptionCreate n c pubs os => if nameOK n then createSubscription s n c pubs os else gap "Subscription name length"
  | .subscriptionConnection n c => subscription s n fun sub => do
    unless connOK c do gap "This libpq connection string is outside the validated syntax"
    return {sub with connection := c}
  | .subscriptionEnabled n yes => subscription s n fun sub => do
    if yes && sub.slotName.isNone then bad "55000"
    if yes then gap "Enabling a subscription schedules a replication worker"
    return {sub with enabled := false}
  | .subscriptionSkip n os => subscription s n fun sub => do
    let lsn ← skipOptions os
    let some pos := sub.wal | gap "Supply the subscription skip and replication origin WAL positions"
    if lsn != 0 && lsn < pos.origin then bad "22023"
    return {sub with wal := some {pos with skip := lsn}}
  | .subscriptionRefresh n _ => subscription s n fun sub => do
    if !sub.enabled then bad "55000"
    gap "REFRESH PUBLICATION requires connecting to the publisher"
  | .subscriptionMembers n a pubs os => subscription s n (subMembers · a pubs os)
  | .subscriptionOptions n os => subscription s n fun sub => do
    allowedOptions ["slot_name","binary"] os
    let mut sn := sub.slotName
    if let some o := os.find? (·.name == "slot_name") then
      let some v := o.value | bad "42601"
      sn ← slot v
      if sub.enabled && sn.isNone then bad "55000"
    return {sub with slotName := sn, binary := ← selectOpt os "binary" sub.binary}
  | .subscriptionDrop n skip _ => do
    let some sub := s.subscriptions.find? (·.name == n) | if skip then return s else bad "42704"
    unless owns s sub.owner do bad "42501"
    if sub.slotName.isSome || sub.syncing || sub.enabled then gap "Dropping a linked or synchronizing subscription can require publisher I/O"
    return {s with subscriptions := s.subscriptions.filter (·.name != n)}

def invalidObjectList : ReplicationDDL → Bool
  | .publicationCreate _ _ objs _ | .publicationMembers _ _ objs =>
    objs.any (fun o => o matches .invalidContinuation ..)
  | _ => false

/-- A single unrecognized option, a bare nonempty libpq keyword and
duplicate publication names have no successful local transition. The
first SQLSTATE still depends on which catalog lookup runs first. -/
inductive Defect where
  | option | connection | publications | defaultFilter
  | declaration (issue : Declaration.Issue)
  deriving BEq, DecidableEq, Repr

private def bareKeyword (info : String) : Bool :=
  !info.isEmpty && info.toList.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_'))

private def publicationKeys := ["publish","publish_via_partition_root"]
private def subscriptionKeys :=
  ["connect","enabled","create_slot","copy_data","slot_name","binary","refresh","synchronous_commit","lsn"] ++ extraNames

private def unknown (keys : List Name) : List ReplicationOption → Bool
  | [o] => nameOK o.name && !keys.contains o.name
  | _ => false

def defect : ReplicationDDL → Option Defect
  | .publicationCreate _ _ [] os | .publicationOptions _ os =>
    if unknown publicationKeys os then some .option else none
  | .publicationMembers _ .add [.table _ [] (some .setToDefault)] => some .defaultFilter
  | .subscriptionCreate _ c _ os =>
    if unknown subscriptionKeys os then some .option
    else if os.isEmpty && bareKeyword c then some .connection else none
  | .subscriptionConnection _ c => if bareKeyword c then some .connection else none
  | .subscriptionMembers _ _ ns os =>
    if unknown subscriptionKeys os then some .option
    else if !decide ns.Nodup && ns.all nameOK && os.isEmpty then some .publications else none
  | .subscriptionOptions _ os | .subscriptionRefresh _ os | .subscriptionSkip _ os =>
    if unknown subscriptionKeys os then some .option else none
  | _ => none

namespace Declaration

/-- An unrepresented option value may require a future proof. Only
a positive local validation error excludes the declaration. -/
private def possible : Result α → Bool
  | .error (.invalid _) => false
  | _ => true

private def publishes (os : List ReplicationOption) : Checks :=
  [(.publish,possible (publishOptions {name := "",owner := "",allTables := false} os))]

def requirements : ReplicationDDL → Checks
  | .publicationCreate _ _ xs os => publishes os ++ members .set xs
  | .publicationMembers _ a xs => members a xs
  | .publicationOptions _ os => publishes os
  | .subscriptionCreate _ conn ns os =>
    [(.connection,!malformed conn),(.publications,decide ns.Nodup),
     (.settings,settings os),(.slot,(startup os).compatible)]
  | .subscriptionConnection _ conn => [(.connection,!malformed conn)]
  | .subscriptionMembers _ _ ns os =>
    [(.publications,decide ns.Nodup),(.settings,settings os)]
  | .subscriptionOptions _ os =>
    [(.settings,settings os && !os.any (fun o =>
      ["create_slot","connect","enabled","copy_data","two_phase"].contains o.name))]
  | .subscriptionSkip _ os => [(.skip,possible (skipOptions os))]
  | .subscriptionRefresh _ os => [(.settings,settings os)]
  | _ => []

theorem compatible {n c pubs os}
    (admitted : Passed (requirements (.subscriptionCreate n c pubs os))) :
    (startup os).compatible = true :=
  admitted .slot _ (by simp [requirements])

end Declaration

def obstruction (cmd : ReplicationDDL) : Option Defect :=
  defect cmd <|> (Declaration.first (Declaration.requirements cmd)).map Defect.declaration

/-- Check only the lookups preceding a guaranteed local failure.
Disabled subscriptions cannot refresh, even when REFRESH options are
unrecognized. In contrast, ADD, DROP and SET check options and names first. -/
private def rejection (s : State) (d : Defect) : ReplicationDDL → Result Empty
  | .publicationCreate n allTables .. => do
    publicationAuthority s n allTables
    bad "42601"
  | .publicationOptions n _ => do
    let _ ← publicationLookup s n
    bad "42601"
  | .publicationMembers n .add [.table ref [] (some .setToDefault)] => do
    let p ← publicationLookup s n
    if p.allTables then bad "55000"
    let r ← relation s ref
    unless s.superuser || r.owned do bad "42501"
    bad "42601"
  | .subscriptionCreate n .. => do
    unless nameOK n do gap "Subscription name length"
    subscriptionAuthority s
    if d == .connection && s.subscriptions.any (·.name == n) then bad "42710"
    bad "42601"
  | .subscriptionRefresh n _ => do
    let sub ← subscriptionLookup s n
    bad (if sub.enabled then "42601" else "55000")
  | .subscriptionConnection n _ | .subscriptionOptions n _ |
    .subscriptionMembers n .. | .subscriptionSkip n _ => do
    let _ ← subscriptionLookup s n
    bad (if d == .publications then "42710" else "42601")
  | _ => gap "The local replication check does not identify the first error"

def transition (s : State) (cmd : ReplicationDDL) : Result State :=
  if invalidObjectList cmd then bad "42601"
  else match defect cmd with
    | some d => match rejection s d cmd with
      | .error e => .error e
      | .ok impossible => nomatch impossible
    | none =>
      -- Keep PostgreSQL's ordered lookup errors. A successful local
      -- transition must also satisfy every declaration requirement.
      match catalogTransition s cmd with
      | .error e => .error e
      | .ok after =>
        match Declaration.first (Declaration.requirements cmd) with
        | none => .ok after
        | some _ => gap "The local publication or subscription requirements conflict"

theorem transition_requires {s cmd after} (step : transition s cmd = .ok after) :
    Declaration.Passed (Declaration.requirements cmd) := by
  unfold transition at step
  split at step
  · contradiction
  split at step
  · split at step
    · contradiction
    · contradiction
  split at step
  · contradiction
  apply (Declaration.clear_iff _).mp
  split at step
  · assumption
  · contradiction

theorem defect_no_successor {cmd d} (h : defect cmd = some d) (s after : State) :
    transition s cmd ≠ .ok after := by
  unfold transition
  split
  · simp [bad]
  rw [h]
  cases hr : rejection s d cmd with
  | error => simp [hr]
  | ok impossible => cases impossible

theorem obstruction_no_successor {cmd d} (h : obstruction cmd = some d) (s after : State) :
    transition s cmd ≠ .ok after := by
  intro step
  have clear := (Declaration.clear_iff _).mpr (transition_requires step)
  cases old : defect cmd with
  | some _ => exact defect_no_successor old s after step
  | none => simp [obstruction,old,clear] at h

theorem invalidObjectList_no_successor {cmd : ReplicationDDL} (h : invalidObjectList cmd = true)
    (s after : State) : transition s cmd ≠ .ok after := by
  simp [transition, h, bad]

structure Certificate (state : Option State) (cmd : ReplicationDDL) where
  before : State
  after : State
  supplied : state = some before
  input : wellFormed before = true
  step : transition before cmd = .ok after
  output : wellFormed after = true

namespace PublicationTargets

/-- A membership change has to resolve *every* explicit table, including
DROP members and the table items interleaved with schema specifications. -/
def objects : ReplicationDDL → List PublicationObject
  | .publicationCreate _ _ xs _ | .publicationMembers _ _ xs => xs
  | _ => []

private def Fails (r : Result α) : Prop := ∃ e, r = .error e

private theorem first {r : Result α} {k : α → Result β}
    (h : Fails r) : Fails (r >>= k) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e,rfl⟩

private theorem later {r : Result α} {k : α → Result β}
    (h : ∀ x, Fails (k x)) : Fails (r >>= k) := by
  cases r with
  | error e => exact ⟨e,rfl⟩
  | ok x => exact h x

private theorem reaches {xs : List α} {init : β} {f : α → β → Result (ForInStep β)}
    (member : x ∈ xs) (stop : ∀ b, Fails (f x b))
    (continues : ∀ y b b', f y b ≠ .ok (.done b')) :
    Fails (forIn xs init f) := by
  induction xs generalizing init with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.forIn_cons]
    rcases List.mem_cons.mp member with rfl|mem
    · exact first (stop init)
    cases eq : f y init with
    | error e => exact ⟨e,rfl⟩
    | ok step =>
      cases step with
      | done b => exact False.elim (continues _ _ _ eq)
      | yield b => exact ih mem

private theorem noEarly {r : Result α} {k : α → Result β} {y : β}
    (h : ∀ x, k x ≠ .ok y) : (r >>= k) ≠ .ok y := by
  cases r with
  | error => intro; contradiction
  | ok x => exact h x

private theorem yielded {a b : α} : (pure (.yield a) : Result (ForInStep α)) ≠ .ok (.done b) := by
  simp [pure,Except.pure]

private theorem missingTable {s : State} {t : TruncateTarget}
    (absent : ∀ r ∈ s.relations, r.id.schema ∈ (t.schema.map List.singleton).getD s.searchPath →
        r.id.name ≠ t.name) :
    Fails (relation s t) := by
  have no : ∀ k ∈ (t.schema.map List.singleton).getD s.searchPath,
      s.relations.find? (·.id == ⟨k,t.name⟩) = none := by
    intro k mem
    apply List.find?_eq_none.mpr
    intro r present hit
    change (r.id.schema == k && r.id.name == t.name) = true at hit
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    exact absent r present (by rw [hit.1]; exact mem) hit.2
  unfold relation
  dsimp only
  split
  · exact ⟨_,rfl⟩
  cases hs : t.schema with
  | none =>
    rw [hs] at no
    simp only [Option.map_none,Option.getD_none] at no
    rw [List.findSome?_eq_none_iff.mpr no]
    exact ⟨_,rfl⟩
  | some k =>
    rw [hs] at no
    dsimp only
    rw [no k (by simp [List.singleton])]
    split
    · split <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

private theorem eitherFails {c : Prop} [Decidable c] {a b : Result α}
    (l : Fails a) (r : Fails b) : Fails (if c then a else b) := by
  split <;> assumption

private theorem neitherOk {c : Prop} [Decidable c] {a b : Result α} {y : α}
    (l : a ≠ .ok y) (r : b ≠ .ok y) : (if c then a else b) ≠ .ok y := by
  split <;> assumption

private theorem unresolved {s : State} {objs : List PublicationObject}
    (member : .table t cols pred ∈ objs) (miss : Fails (relation s t)) :
    Fails (resolveMembers s action objs) := by
  unfold resolveMembers
  apply first
  apply reaches member
  · intro b
    apply eitherFails
    · exact ⟨_,rfl⟩
    · exact first miss
  · intro obj acc next
    cases obj <;> dsimp only
    all_goals repeat' first | exact yielded | apply neitherOk | (apply noEarly; intro _) | split

private theorem noMembership {s : State} {objs : List PublicationObject}
    (member : .table t cols pred ∈ objs) (miss : Fails (relation s t)) :
    Fails (membership s p action objs) := by
  unfold membership
  dsimp only
  have impossible : Fails (resolveMembers s action objs) := unresolved member miss
  split
  · apply later
    intro
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact first impossible
  · split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact first impossible

private theorem noTransition {s : State} {cmd : ReplicationDDL}
    (member : .table t cols pred ∈ objects cmd) (miss : Fails (relation s t)) :
    Fails (catalogTransition s cmd) := by
  cases cmd <;> simp only [objects,List.not_mem_nil] at member
  · unfold catalogTransition
    dsimp only
    apply later
    intro
    split
    · exact ⟨_,rfl⟩
    apply later
    intro
    split
    · rename_i h
      simp [List.isEmpty_iff.mp h] at member
    · apply first
      apply noMembership (cols := cols) (pred := pred) _ miss
      apply List.mem_append_right
      apply List.mem_filter.mpr
      exact ⟨member,rfl⟩
  · unfold catalogTransition publication
    apply later
    intro
    exact first (noMembership member miss)

/-- The result is independent of error order, permissions, row filters
and publication state. It uses only the input relation projection. -/
theorem noCertificate {s : State} {cmd : ReplicationDDL} {t : TruncateTarget}
    (member : .table t cols pred ∈ objects cmd)
    (absent : ∀ r ∈ s.relations, r.id.schema ∈ (t.schema.map List.singleton).getD s.searchPath →
        r.id.name ≠ t.name) :
    ¬ Nonempty (Certificate (some s) cmd) := by
  rintro ⟨c⟩
  have eq : s = c.before := Option.some.inj c.supplied
  have step := c.step
  rw [← eq] at step
  obtain ⟨e,failed⟩ := noTransition member (missingTable absent)
  cases h : defect cmd with
  | some d => exact defect_no_successor h _ _ step
  | none => simp [transition,h,failed,bad] at step; split at step <;> contradiction

end PublicationTargets

end SQLean.ReplicationContract
