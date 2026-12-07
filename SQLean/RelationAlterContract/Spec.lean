import SQLean.RelationSettingsContract.Spec
import SQLean.ForeignContract.Spec
import SQLean.TypeDefinitionContract.Spec

namespace SQLean.RelationAlterContract
open Advanced
abbrev TypeId := TypeDefinitionContract.Id
abbrev Options := ForeignContract.Options

def profileName := "sqlean-pg16-relation-alterations-v0.1"

structure Attribute where
  name : Name
  type : Name
  ordinal : Nat
  notNull : Bool
  identity : String
  generated : String
  defaultSql : Option String
  options : Options
  foreignOptions : Options
  deriving Repr, BEq, DecidableEq, Inhabited

structure Check where
  name : Name
  kind : String
  validated : Bool
  deferrable : Bool
  deferred : Bool
  independent : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure Relation where
  id : TypeId
  kind : String
  owned : Bool
  systemProtected : Bool
  hasChildren : Bool
  empty : Bool
  physicalSlots : Nat
  columns : List Attribute
  constraints : List Check
  options : Options
  toastOptions : Option Options
  foreignOptions : Options
  foreignValidatorAbsent : Bool
  tablespace : Name
  accessMethod : Option Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure PhysicalField where
  name : Name
  typeOid : Nat
  modifier : Int
  collation : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure InheritanceField extends PhysicalField where
  inheritanceCount : Nat
  isLocal : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

structure TableLinks where
  id : TypeId
  parents : List TypeId
  ofType : Option TypeId
  permanent : Bool
  partition : Bool
  transitionTrigger : Bool
  fields : List InheritanceField
  deriving Repr, BEq, DecidableEq, Inhabited

structure CompositeType where
  id : TypeId
  freestanding : Bool
  usable : Bool
  fields : List PhysicalField
  deriving Repr, BEq, DecidableEq, Inhabited

structure ClusterIndex where
  id : TypeId
  table : TypeId
  clusterable : Bool
  partialIndex : Bool
  valid : Bool
  clustered : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete indexes of the selected tables and the physical attributes and
direct parents recorded for inheritance or typed-table edits. -/
structure Relationships where
  tables : List TableLinks
  indexes : List ClusterIndex
  types : List CompositeType
  closedTypes : List Name
  deriving Repr, BEq, DecidableEq, Inhabited

structure State where
  database : Name
  schemas : List Name
  usableSchemas : List Name
  searchPath : List Name
  closedNames : List Name
  relations : List Relation
  tablespaces : List Name
  writableSpaces : List Name
  defaultSpace : Name
  methods : List Name
  superuser : Bool
  relationships : Option Relationships := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Relationships.legal (s : State) (l : Relationships) : Bool :=
  (l.tables.map (·.id)).Nodup && (l.indexes.map (·.id)).Nodup && (l.types.map (·.id)).Nodup &&
  (l.indexes.filter (·.clustered) |>.map (·.table)).Nodup && l.closedTypes.Nodup &&
  l.types.all (fun t => l.closedTypes.contains t.id.name && s.schemas.contains t.id.schema &&
    (t.fields.map (·.name)).Nodup) &&
  l.indexes.all (fun i => s.relations.any (fun r => r.id == i.id && r.kind == "i") &&
    i.table.schema == i.id.schema && s.relations.any (·.id == i.table)) &&
  l.tables.all fun t =>
    t.parents.Nodup && !t.parents.contains t.id && t.parents.all (fun id => (s.relations.find? (·.id == id)).any (·.hasChildren)) &&
    t.fields.all (fun a => a.typeOid > 0 && a.inheritanceCount ≤ 32767 && (a.isLocal || a.inheritanceCount > 0)) &&
    (l.types.find? (fun ty => ty.id == t.id && !ty.freestanding)).all (fun ty => ty.fields == t.fields.map (·.toPhysicalField)) &&
    (s.relations.find? (·.id == t.id)).any fun r => (r.columns.map (·.name)) == t.fields.map (·.name)

def legal (s : State) : Bool :=
  s.relationships.all (Relationships.legal s) &&
  s.searchPath.Nodup && s.searchPath.all s.usableSchemas.contains && s.usableSchemas.all s.schemas.contains &&
    s.schemas.Nodup && s.closedNames.Nodup && s.tablespaces.contains s.defaultSpace &&
    (s.relations.map (·.id)).Nodup && s.writableSpaces.all s.tablespaces.contains &&
    s.relations.all (fun r => s.schemas.contains r.id.schema && s.closedNames.contains r.id.name &&
      ["r","p","i","I","S","v","m","f","c"].contains r.kind && r.physicalSlots ≤ 1600 &&
      (r.columns.map (·.name)).Nodup && (r.columns.map (·.ordinal)).Nodup && (r.constraints.map (·.name)).Nodup &&
      r.columns.all fun c => 0 < c.ordinal && c.ordinal ≤ r.physicalSlots && ["","a","d"].contains c.identity &&
        ["","s"].contains c.generated && (c.identity.isEmpty || (c.notNull && c.generated.isEmpty)))

inductive Issue where
  | rejected (code : String) | uncovered (detail : String)
  deriving Repr, BEq, DecidableEq
abbrev Eval (α : Type) := Except Issue α
private def err {α} (c : String) : Eval α := .error (.rejected c)
private def outside {α} (detail : String) : Eval α := .error (.uncovered detail)

private def findRelation (s : State) (name : ForeignRelationName) (guarded : Bool) : Eval (Option Relation) := do
  unless name.indirection.isEmpty do err "42601"
  let (ns,n) ← match name.path with
    | [n] => pure (none,n)
    | [ns,n] => pure (some ns,n)
    | [db,ns,n] => if db == s.database then pure (some ns,n) else err "0A000"
    | _ => err "42601"
  if let some schema := ns then
    if schema == "pg_temp" then outside "session temporary schema"
    unless s.schemas.contains schema do if guarded then return none else err "3F000"
    unless s.usableSchemas.contains schema do err "42501"
  unless s.closedNames.contains n do outside "complete relation name inventory"
  let r := (ns.map List.singleton |>.getD s.searchPath).findSome? (fun schema => s.relations.find? (·.id == ⟨schema,n⟩))
  if r.isNone && !guarded then err "42P01" else pure r

private def findColumn (r : Relation) (n : Name) : Eval Attribute :=
  match r.columns.find? (·.name == n) with
  | some c => pure c
  | none => if ["ctid","xmin","xmax","cmin","cmax","tableoid"].contains n then outside "system column" else err "42703"

private def updateColumn (r : Relation) (c : Attribute) :=
  {r with columns := r.columns.map fun (old : Attribute) => if c.ordinal == old.ordinal then c else old}

private def foreignOptions (old : Options) (es : List ForeignOption) (unchecked : Bool) : Eval Options :=
  match ForeignContract.applyOptions unchecked old es with
  | .ok opts => pure opts
  | .error .duplicate => err "42710"
  | .error .missing => err "42704"
  | _ => outside "foreign data wrapper validator"

private def optionValue (entry : RelationOption) := match entry.value with
  | some (.number s) | some (.identifier s) | some (.text s) | some (.keyword s) => s
  | none => "true"

private def setOption (old : Options) (name value : String) (reset : Bool) :=
  let remaining := old.filter (·.1 != name)
  if reset then remaining else remaining ++ [(name,value)]

private def editOptions (r : Relation) (col : Option Name) (reset : Bool) (entries : List RelationOption) : Eval Relation := do
  unless (entries.map (·.name)).Nodup || reset do err "22023"
  let mut changed := r
  for entry in entries do
    let value := optionValue entry
    if reset && entry.value.isSome then err "42601"
    if let some name := col then
      unless ["r","p","f","m","i","I"].contains r.kind do err "42809"
      let c ← findColumn changed name
      let [key] := entry.name | outside "qualified attribute option"
      if !reset then
        if ["n_distinct","n_distinct_inherited"].contains key then
          let some n := value.toInt? | outside "floating attribute option"
          unless n ≥ -1 && n ≤ 1000000 do outside "attribute option range"
        else err "22023"
      changed := updateColumn changed {c with options := setOption c.options key value reset}
    else
      unless r.kind == "r" || r.kind == "m" do outside "relation access method options"
      let (toast,key) ← match entry.name with
        | [k] => pure (false,k) | ["toast",k] => pure (true,k) | _ => err "22023"
      if toast && r.toastOptions.isNone then outside "relation without a TOAST table"
      let old := if toast then changed.toastOptions.getD [] else changed.options
      unless reset do
        if key == "parallel_workers" && !toast then
          let some v := value.toInt? | outside "parallel worker option input"
          unless 0 ≤ v && v ≤ 1024 do err "22023"
        else if key == "vacuum_index_cleanup" then
          unless ["auto","on","off","yes","no","true","false","1","0"].contains value.toLower do
            outside "index cleanup option input"
        else outside "registered relation option"
      let next := setOption old key value reset
      changed := if toast then {changed with toastOptions := some next} else {changed with options := next}
  return changed

private def alterStep (s : State) (r : Relation) (cmd : RelationAlterStep) : Eval Relation := do
  if r.systemProtected || r.hasChildren then outside "protected relation or inherited operations"
  match cmd with
  | .reloptions c reset opts => editOptions r c reset opts
  | .foreignOptions name opts =>
    unless r.kind == "f" do err "42809"
    match name with
    | some n =>
      let c ← findColumn r n
      return updateColumn r {c with foreignOptions := ← foreignOptions c.foreignOptions opts r.foreignValidatorAbsent}
    | none => return {r with foreignOptions := ← foreignOptions r.foreignOptions opts r.foreignValidatorAbsent}
  | .dropExpression name guarded =>
    unless ["r","f","p"].contains r.kind do err "42809"
    let c ← findColumn r name
    if c.generated.isEmpty then if guarded then return r else err "55000"
    return updateColumn r {c with generated := "",defaultSql := none}
  | .dropIdentity name guarded =>
    unless ["r","f","p"].contains r.kind do err "42809"
    let c ← findColumn r name
    if c.identity.isEmpty then if guarded then return r else err "55000"
    outside "owned sequence and dependencies"
  | .changeIdentity name _ | .addIdentity name .. =>
    unless ["r","p","f"].contains r.kind do err "42809"
    let c ← findColumn r name
    match cmd with
    | .changeIdentity _ opts =>
      if c.identity.isEmpty then err "55000"
      if let [.numericRestart literal] := opts then
        if literal.toList.any (fun ch => ['.','e','E'].contains ch) then err "22P02"
      outside "owned sequence alteration"
    | _ =>
      if !c.notNull then err "55000"
      if !c.identity.isEmpty || !c.generated.isEmpty || c.defaultSql.isSome then outside "identity conflict"
      outside "identity sequence creation"
  | .alterConstraint n attrs =>
    let some c := r.constraints.find? (·.name == n) | err "42704"
    unless c.kind == "f" do err "42809"
    unless c.independent do outside "constraint trigger dependencies"
    let deferrable := attrs.contains (.deferrable true) || attrs.contains (.initiallyDeferred true)
    return {r with constraints := r.constraints.map fun x => if x.name == n then
      {x with deferrable, deferred := attrs.contains (.initiallyDeferred true)} else x}
  | .validateConstraint n =>
    let some c := r.constraints.find? (·.name == n) | err "42704"
    unless c.kind == "c" || c.kind == "f" do err "42809"
    unless c.validated || (r.empty && c.independent) do outside "constraint validation scan"
    return {r with constraints := r.constraints.map fun x => if x.name == n then {x with validated := true} else x}
  | .dropConstraint n guarded _ =>
    let some c := r.constraints.find? (·.name == n) | if guarded then return r else err "42704"
    unless c.independent && c.kind == "c" do outside "constraint dependencies"
    return {r with constraints := r.constraints.filter (·.name != n)}
  | .detach .. | .attach .. =>
    if r.kind == "r" then err "42P17"
    unless ["I","p"].contains r.kind do err "42809"
    outside "partition relationships, bounds and dependencies"
  | .column guarded defn =>
    unless ["r","p","f"].contains r.kind do err "42809"
    let .table (.column col rules) := defn | outside "foreign or complex column definition"
    if r.columns.any (·.name == col.name) then if guarded then return r else err "42701"
    unless DDLContract.userColumn col.name do outside "reserved column name"
    if r.physicalSlots == 1600 then err "54011"
    unless rules.all (fun c => c.name.isNone && c.attributes.isEmpty &&
        (c.clause == .defaultStorage || c.clause == .defaultCompression)) &&
      (rules.map (·.clause)).eraseDups.length == rules.length && !col.unique && !col.primaryKey && col.defaultValue.isNone do outside "new column constraints or defaults"
    unless col.type.modifiers.isEmpty do outside "column modifiers"
    unless [TypeName.int,.smallInt,.bigInt,.bool,.text].contains col.type.name do outside "new column type"
    if col.nullable == some false && !r.empty then err "23502"
    let c : Attribute := ⟨col.name,SelectContract.typeNameLabel col.type.name,r.physicalSlots+1,col.nullable == some false,"","",none,[],[]⟩
    return {r with columns := r.columns ++ [c], physicalSlots := r.physicalSlots+1}
  | .accessMethod n =>
    unless ["r","m"].contains r.kind do err "42809"
    unless s.methods.contains n do err "42704"
    if r.accessMethod == some n then return r
    outside "access method rewrite"
  | .tablespace n =>
    unless s.tablespaces.contains n do err "42704"
    unless n == s.defaultSpace || s.writableSpaces.contains n do err "42501"
    if n == r.tablespace then return r
    outside "storage and tablespace dependencies"
  | .constraint (.check rule) =>
    if let .check .setToDefault := rule.clause then err "42601"
    outside "constraint analysis and data scan"
  | _ => outside "relation alteration and dependent catalog effects"

private def replaceLinks (l : Relationships) (t : TableLinks) :=
  {l with tables := l.tables.map (fun (original : TableLinks) => if original.id == t.id then t else original)}

private def cluster (s : State) (r : Relation) (index : Option Name) : Eval State := do
  unless ["r","m"].contains r.kind do err "42809"
  let some l := s.relationships | outside "pg_index and index access methods"
  let selected ← index.mapM fun name => do
    unless s.closedNames.contains name do outside "complete index name lookup"
    let id : TypeId := ⟨r.id.schema,name⟩
    let some target := s.relations.find? (·.id == id) | err "42704"
    unless target.kind == "i" do err "42809"
    let some i := l.indexes.find? (·.id == id) | outside "pg_index entry"
    unless i.table == r.id do err "42809"
    unless i.clusterable && !i.partialIndex && i.valid do err "0A000"
    return id
  let indexes := l.indexes.map fun i => if i.table == r.id then {i with clustered := selected == some i.id} else i
  return {s with relationships := some {l with indexes}}

private def tableOf (s : State) (r : Relation) (name : Option (List Name)) : Eval State := do
  unless ["r","p"].contains r.kind do err "42809"
  let some l := s.relationships | outside "typed table dependency and composite type inventory"
  let some t := l.tables.find? (·.id == r.id) | outside "typed table metadata"
  let ofType ← name.mapM fun ns => do
    let (schemas,n) ← match ns with
      | [n] => pure (s.searchPath,n)
      | [sc,n] => do
        unless s.schemas.contains sc do err "3F000"
        unless s.usableSchemas.contains sc do err "42501"
        pure ([sc],n)
      | _ => outside "database-qualified composite type"
    unless l.closedTypes.contains n do outside "complete composite type names"
    let some ty := schemas.findSome? (fun sc => l.types.find? (·.id == ⟨sc,n⟩)) | err "42704"
    unless ty.freestanding do err "42809"
    unless ty.usable do err "42501"
    unless t.parents.isEmpty do err "42809"
    unless t.fields.map (·.toPhysicalField) == ty.fields do err "42804"
    return ty.id
  if name.isNone && t.ofType.isNone then err "42809"
  return {s with relationships := some (replaceLinks l {t with ofType})}

private def inheritTable (s : State) (r : Relation) (add : Bool) (name : ForeignRelationName) : Eval State := do
  unless ["r","p","f"].contains r.kind do err "42809"
  let some l := s.relationships | outside "table inheritance and physical attributes"
  let some t := l.tables.find? (·.id == r.id) | outside "child inheritance inventory"
  if t.partition || (add && (t.ofType.isSome || r.kind == "p")) then err "42809"
  let some parent ← findRelation s name false | err "42P01"
  let some p := l.tables.find? (·.id == parent.id) | outside "parent inheritance inventory"
  unless ["r","p","f"].contains parent.kind do outside "inheritance parent relation kind"
  if add then
    unless s.superuser || parent.owned do err "42501"
    unless t.permanent && p.permanent do outside "temporary inheritance"
    if parent.kind == "p" || p.partition then err "42809"
    if t.id == p.id then err "42P07"
    if r.hasChildren then outside "descendant graph for inheritance cycle detection"
    if t.transitionTrigger then err "0A000"
    if t.parents.contains p.id then err "42P07"
  else unless t.parents.contains p.id do err "42P01"
  unless parent.constraints.isEmpty do outside "merging inherited constraint identities"
  let mut fields := t.fields
  for source in p.fields do
    let some dest := fields.find? (·.name == source.name) | if add then err "42804" else outside "inherited physical attribute"
    if add then
      unless dest.typeOid == source.typeOid && dest.modifier == source.modifier do err "42804"
      unless dest.collation == source.collation do err "42P21"
      let src ← findColumn parent source.name
      let col ← findColumn r dest.name
      unless (!src.notNull || col.notNull) && src.generated == col.generated do err "42804"
      unless dest.inheritanceCount < 32767 do err "54000"
    else unless dest.inheritanceCount > 0 do outside "inherited attribute count"
    let count := if add then dest.inheritanceCount + 1 else dest.inheritanceCount - 1
    fields := fields.map fun f => if f.name == dest.name then {f with inheritanceCount := count,isLocal := f.isLocal || count == 0} else f
  let parents := if add then t.parents ++ [p.id] else t.parents.erase p.id
  let rels := s.relations.map fun (old : Relation) => if add && old.id == p.id then {old with hasChildren := true} else old
  return {s with relations := rels, relationships := some (replaceLinks l {t with parents,fields})}

def evaluate (s : State) (cmd : RelationAlteration) : Eval State := do
  if let some code := ConstraintActions.relation cmd then err code
  unless legal s do outside "consistent relation catalog"
  match cmd.target with
  | .allInTablespace src roles dest _ =>
    unless s.tablespaces.contains src && s.tablespaces.contains dest do err "42704"
    unless roles.isEmpty do outside "tablespace role selection"
    if src == "pg_global" || dest == "pg_global" then err "22023"
    unless dest == s.defaultSpace || s.writableSpaces.contains dest do err "42501"
    if src == dest then return s
    outside "tablespace-wide relation and locking inventory"
  | .relation guarded _ name steps =>
    let some r ← findRelation s name guarded | return s
    unless RelationSettingsContract.accepts cmd.kind r.kind do err "42809"
    unless r.owned || s.superuser do err "42501"
    let [step] := steps | outside "multi-pass ALTER TABLE scheduling"
    if r.systemProtected then outside "protected relation"
    match step with
    | .cluster i => return ← cluster s r i
    | .inherit add parent => return ← inheritTable s r add parent
    | .ofType ty => return ← tableOf s r ty
    | _ => pure ()
    let next ← alterStep s r step
    let mut links := s.relationships
    if let some l := links then
      if let some t := l.tables.find? (·.id == r.id) then
        if let .column .. := step then
          if t.ofType.isSome then err "42809"
          if let some c := next.columns[r.columns.length]? then
            let (oid,collation) ← match c.type with
              | "int2" => pure (21,0) | "int4" => pure (23,0) | "int8" => pure (20,0)
              | "bool" => pure (16,0) | "text" => pure (25,100) | _ => outside "new physical column type"
            let field : InheritanceField := ⟨⟨c.name,oid,-1,collation⟩,0,true⟩
            let fields := t.fields ++ [field]
            let types := l.types.map fun (ty : CompositeType) =>
              if !ty.freestanding && ty.id == r.id then {ty with fields := fields.map (·.toPhysicalField)} else ty
            links := some (replaceLinks {l with types} {t with fields})
    return {s with relationships := links, relations := s.relations.map fun old => if old.id == r.id then next else old}

def Transition (s : State) (cmd : RelationAlteration) (after : State) :=
  legal s = true ∧ evaluate s cmd = .ok after ∧ legal after = true

structure Certificate (s : State) (cmd : RelationAlteration) where
  after : State
  valid : Transition s cmd after

theorem noSuccessor {s cmd code} (h : evaluate s cmd = .error (.rejected code)) :
    ¬ ∃ after, Transition s cmd after := by
  rintro ⟨_,_,applied,_⟩
  rw [h] at applied
  contradiction
theorem noSuccessor_of_action (h : ConstraintActions.relation cmd = some code) :
    ¬ ∃ after, Transition s cmd after := by
  apply noSuccessor (code := code)
  unfold evaluate
  rw [h]
  rfl

end SQLean.RelationAlterContract
