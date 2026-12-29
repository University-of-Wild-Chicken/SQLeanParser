import SQLean.SequenceContract.Spec
import SQLean.SelectContract.Checker
import SQLean.InitialCatalog.Types

namespace SQLean.SequenceContract
open Advanced NominalContract SelectContract

/-- Even if an earlier namespace supplies another fully defined type
with this spelling, it cannot be one of PostgreSQL's integer type OIDs. -/
def nonIntegerBuiltin (n : Name) :=
  (integerAlias? n).isNone && InitialCatalog.catalogNames.contains n

private def need (p : Prop) [Decidable p] (e : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error e
private def incomplete := unsupported "sequence.catalog" "Supply consistent sequence, role, namespace, type and relation inventories"
private def badBounds := invalid "postgresql.22023" "The increment, bounds, START, RESTART/current value or cache is out of range"
private def duplicate := invalid "postgresql.42601" "Conflicting or redundant sequence options"
private def noUsage := unsupported "sequence.namespace" "Qualified relation lookup requires a known usable schema"

private def dependency (s : State) (tables : Advanced.Catalog) (id : Identity) (owner : Name)
    (old : Option OwnedColumn) : (req : Option (Option SequenceColumn)) →
      Except Failure {c // Ownership s tables id owner old req c}
  | none => pure ⟨_,.preserve⟩
  | some none => pure ⟨_,.detach⟩
  | some (some req) => do
    if missingSchema s req.table && req.table.schema.all (fun n => !n.startsWith "pg_") then
      throw (invalid "postgresql.3F000" "The dependency schema does not exist")
    let ⟨complete⟩ ← need (closed s req.table = true) incomplete
    let ⟨usage⟩ ← need (usable s req.table = true) noUsage
    match resolved : findRelation s req.table with
    | none =>
      if req.table.name == id.name && req.table.schema.all (· == id.schema) &&
          (req.table.schema.isSome || s.types.searchPath.contains id.schema) then
        throw (invalid "postgresql.42809" "The newly created sequence cannot own itself")
      throw (invalid "postgresql.42P01" "The dependency table does not exist")
    | some target =>
      if s.sequences.entries.any (·.id == target) then
        throw (invalid "postgresql.42809" "The owner relation is a sequence")
      unless (ownerAt s target).isSome do throw (unsupported "sequence.column" "OWNED BY requires a registered ordinary table")
      if ["ctid","xmin","cmin","xmax","cmax","tableoid"].contains req.column then
        throw (unsupported "sequence.column" "System column dependencies require physical attribute metadata")
      if target.schema != id.schema || !(ownerAt s target).any (·.owner == owner) then
        throw (invalid "postgresql.55000" "The owner table must share schema and owner with the sequence")
      let ⟨ok⟩ ← need (referenceOK s tables id owner ⟨target,req.column⟩ = true)
        (invalid "postgresql.42703" "The table has no such owner column")
      return ⟨_,.attach complete usage resolved ok⟩

private def optionFailure (s : State) (opts : List SequenceOption) : Failure :=
  match opts.find? (fun o => !regularOption o) with
  | some (.ownedName [_]) => invalid "postgresql.42601" "OWNED BY requires a table column or NONE"
  | some (.asInterval _) => invalid "postgresql.22023" "An interval cannot be a sequence's integer type"
  | some (.asNamed ns) =>
    if ns.length > 2 then unsupported "sequence.type_lookup" "Qualified sequence type needs the current database"
    else
      let parts := ns.reverse
      let name := parts.headD ""
      let schemas := if parts.tail.isEmpty then s.types.searchPath else parts.tail
      let known := schemas.any (fun schema => s.types.otherTypes.contains ⟨schema,name⟩ || s.types.enums.any (·.id == ⟨schema,name⟩))
      if parts.tail.any (fun ns => !ns.startsWith "pg_" && !s.roles.schema.namespaces.any (·.name == ns)) then
        invalid "postgresql.3F000" "The sequence type schema does not exist"
      else if !parts.tail.all s.sequences.usageSchemas.contains then
        unsupported "sequence.type_lookup" "Supply a usable namespace for the sequence type"
      else if known && ((integerAlias? name).isNone || !parts.tail.isEmpty || shadowed s name) ||
          schemas.contains "pg_catalog" && nonIntegerBuiltin name then
        invalid "postgresql.22023" "The sequence type must resolve to smallint, integer or bigint"
      else if !known && s.sequences.closedTypeNames.contains name &&
          ((integerAlias? name).isNone || !schemas.contains "pg_catalog") then
        invalid "postgresql.42704" "The named sequence type does not exist"
      else unsupported "sequence.type_lookup" "Supply the sequence type identity in the effective search path"
  | _ => unsupported "sequence.option" "The sequence option requires additional name resolution"

private def optionDiagnostic : OptionIssue → Failure
  | .duplicate => duplicate
  | .standaloneName => invalid "postgresql.42601" "SEQUENCE NAME requires a column identity declaration"
  | .standaloneLogging => invalid "postgresql.XX000" "LOGGED and UNLOGGED are not standalone options"
  | .literal => invalid "postgresql.22P02" "Sequence options require a signed bigint integer"
  | .overflow => invalid "postgresql.22003" "The sequence option lies outside the bigint range"
  | .bounds => badBounds

private def validateParameters (s : State) (old : Option Parameters) (opts : List SequenceOption) :
    Except Failure Unit := do
  if let some e := scanIssue [] opts then throw (optionDiagnostic e)
  if let some typ := opts.find? (fun o => o matches .asNamed _ | .asInterval _) then
    throw (optionFailure s [typ])
  if let some e := parameterIssue old opts then throw (optionDiagnostic e)

private def certifyOptions (s : State) (old : Option Parameters) (opts : List SequenceOption) :
    Except Failure (PLift ((opts.map optionKey).Nodup ∧ opts.all regularOption = true ∧
      (parameters old opts).legal = true)) := do
  let ⟨unique⟩ ← need (opts.map optionKey).Nodup duplicate
  let ⟨options⟩ ← need (opts.all regularOption = true) (optionFailure s opts)
  let ⟨bounds⟩ ← need ((parameters old opts).legal = true) badBounds
  return ⟨unique,options,bounds⟩

private def step (grants : Option CreationGrants) (s : State) (tables : Advanced.Catalog) (actor : RoleContract.Entry) :
    (cmd : SequenceDDL) → Except Failure {out // Transition s tables actor cmd out grants}
  | ⟨true,cond,ref,opts,kind⟩ => do
    let ⟨complete⟩ ← need (creationLookupClosed s ref kind = true) incomplete
    -- Without IF NOT EXISTS, init_params precedes DefineRelation. OWNED BY
    -- is processed after creation, including its unqualified-name error.
    let effective := boundOptions s opts
    unless cond do validateParameters s none effective
    match resolved : createNamespace s ref kind with
    | none => throw (unsupported "sequence.namespace" "Supply an effective creation namespace")
    | some id =>
      if kind != .temporary && missingSchema s ref then
        throw (invalid "postgresql.3F000" "The creation schema does not exist")
      if kind == .temporary && !s.sequences.tempPrivilege then
        throw (invalid "postgresql.42501" "The session lacks TEMP privilege on the database")
      unless kind == .temporary || s.sequences.createSchemas.contains id.schema do
        throw (invalid "postgresql.42501" "The current role lacks CREATE on the target schema")
      let ⟨ns⟩ ← need (createAllowed s id kind = true) incomplete
      if used : s.types.relations.contains id = true then
        if c : cond = true then
          return ⟨s,by simpa only [c] using (TransitionWith.exists (grants := grants) (tables := tables) (actor := actor) (opts := opts) complete resolved ns used)⟩
        throw (invalid "postgresql.42P07" "The relation name is occupied")
      else
        -- A conflicting type is discovered during creation, after init_params.
        if cond then validateParameters s none effective
        if s.types.enums.any (·.id == id) then throw (invalid "postgresql.42710" "An enum type occupies the sequence name")
        let ⟨fresh⟩ ← need ((!s.types.enums.any (·.id == id) && !s.types.otherTypes.contains id) = true)
          (unsupported "sequence.type" "A type or a movable autogenerated array occupies the sequence name")
        let recipients ← (show Except Failure {ns // granteesFor s id grants = some ns} from
          match granteesFor s id grants with
          | some ns => pure ⟨ns,rfl⟩
          | none => throw (unsupported "sequence.default_acl" "Customized defaults require the matching ACL templates and expanded object ACL registry"))
        let ⟨unshadowed⟩ ← need (stableNames s tables id kind = true)
          (unsupported "sequence.visibility" "Creation could change another schema's relation visibility")
        let ⟨unique,options,bounds⟩ ← certifyOptions s none effective
        let dep ← dependency s tables id actor.name none (ownedOption opts)
        return ⟨_,.create complete resolved ns used fresh recipients.property unshadowed options unique bounds dep.property⟩
  | ⟨false,_,_,_,.temporary⟩ | ⟨false,_,_,_,.unlogged⟩ => throw (invalid "sequence.persistence" "ALTER SEQUENCE has no persistence prefix")
  | ⟨false,cond,ref,opts,.permanent⟩ => do
    let ⟨complete⟩ ← need (closed s ref = true) incomplete
    let ⟨nonempty⟩ ← need (opts ≠ []) (invalid "postgresql.42601" "ALTER SEQUENCE needs options")
    if unknown : missingSchema s ref = true then
      let ⟨absent⟩ ← need (findRelation s ref = none) incomplete
      if c : cond = true then
        return ⟨s,by simpa only [c] using (TransitionWith.missingNamespace (grants := grants)
          (tables := tables) (actor := actor) complete unknown absent nonempty)⟩
      throw (invalid "postgresql.3F000" "The target schema does not exist")
    let ⟨usage⟩ ← need (usable s ref = true) noUsage
    match resolved : findRelation s ref with
    | none =>
      if c : cond = true then
        return ⟨s,by simpa only [c] using (TransitionWith.missing (grants := grants) (tables := tables) (actor := actor) complete usage resolved nonempty)⟩
      throw (invalid "postgresql.42P01" "The sequence does not exist")
    | some id =>
      match bound : s.sequences.entries.find? (fun (v : Row) => decide (v.id = id)) with
      | none =>
        if (ownerAt s id).isSome then throw (invalid "postgresql.42809" "The relation is a table")
        throw (unsupported "sequence.kind" "The resolved relation has no sequence metadata")
      | some r =>
        have same : r.id = id := of_decide_eq_true (List.find?_some (p := fun (e : Row) => decide (e.id = id)) bound)
        let ⟨ordinary⟩ ← need (r.identity = false) (unsupported "sequence.identity" "Identity sequence dependencies require ALTER TABLE metadata")
        let ⟨permission⟩ ← need (DatabaseContract.canOwn s.roles actor r.owner = true)
          (if s.roles.roles.memberships.isSome then invalid "postgresql.42501" "The role does not own the sequence"
           else unsupported "sequence.owner" "Supply the membership graph to resolve inherited ownership")
        let effective := boundOptions s opts
        validateParameters s (some r.params) effective
        let ⟨unique,options,bounds⟩ ← certifyOptions s (some r.params) effective
        let dep ← dependency s tables r.id r.owner r.ownedBy (ownedOption opts)
        return ⟨_,.alter (r := r) complete usage (same.symm ▸ resolved) (List.mem_of_find?_eq_some bound)
          ordinary permission nonempty options unique bounds dep.property⟩

def check (tables : Advanced.Catalog) (schemas : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (types : Option Snapshot) (sequences : Option Inventory) (cmd : SequenceDDL) (fuel : Nat := 1024) (grants : Option CreationGrants := none) :
    Except Failure (Certificate tables schemas roles types sequences cmd grants) := do
  if fuel == 0 then throw exhausted
  match h : schemas, r : roles, t : types, q : sequences with
  | some schema,some roleData,some typesData,some inventory =>
    let s : State := ⟨⟨schema,roleData⟩,typesData,inventory⟩
    let ⟨ok⟩ ← need (s.legal tables = true) incomplete
    match current : s.roles.lookup s.sequences.actor with
    | none => throw incomplete
    | some actor =>
      let out ← step grants s tables actor cmd
      let ⟨legal⟩ ← need (out.val.legal tables = true) incomplete
      return ⟨s,h,r,t,q,ok,actor,current,out.val,out.property,legal⟩
  | _,_,_,_ => throw incomplete

end SQLean.SequenceContract
