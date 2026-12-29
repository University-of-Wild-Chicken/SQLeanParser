import SQLean.DDLContract.TableStorage
import SQLean.ViewDefinitionContract.Json

/-! The creation namespace, CREATE permission and the session's temporary
schema are shared with SELECT INTO. These observations do not determine
an arbitrary table's storage, source columns or partition tree. -/
namespace SQLean.DDLContract.CreationLookup
open Advanced SelectContract
open TableStorage (Site opening)

def conditions := [
  "The table namespace gives PostgreSQL 16.15 effective privileges, complete relation and type names, and the active search path with its implicit schemas. The tables are physical tables.",
  "The session and schema owner are stable. Ordinary tables use the stock heap, builtins and default tablespaces. Outputs describe the namespace and tables before transaction-end actions. No extension installation, event triggers or concurrent DDL intervene."]

def placementConditions := [
  "viewDefinitions identifies this session's real temporary namespace and TEMP privilege."]

private def active (s : TableNamespace.State) (v : ViewDefinitionContract.State) : Bool :=
  let tmp := v.temporarySchema
  let n := (tmp.drop 8).toString.toNat?
  n.any (fun id => id > 0 && tmp == "pg_temp_" ++ toString id) &&
    s.searchPath.filter (·.startsWith "pg_temp_") == [tmp] &&
    v.canCreateTemporary == s.createSchemas.contains tmp

/-- Permanent and unlogged tables can use an ordinary creation schema
without the temporary identity. A path containing pg_temp_N
alone never identifies that schema as the session's own. -/
def placement? (s : TableNamespace.State) (tables : Catalog) (c : CreateTable)
    (views : Option ViewDefinitionContract.State) : Option Site := do
  guard (c.schema.isNone && exactName c.name && s.searchPath.contains s.creationSchema &&
    s.searchPath.contains "pg_catalog" && !s.searchPath.contains "pg_temp" &&
    (ConstraintActions.table c).isNone && !badPartitionStrategy c)
  match views with
  | none =>
    guard (c.options.persistence != .temporary && !s.creationSchema.startsWith "pg_")
    return TableStorage.site s c true true none false
  | some v =>
    guard (ViewDefinitionContract.legal s v tables && active s v &&
      (!s.creationSchema.startsWith "pg_" || s.creationSchema == v.temporarySchema))
    return TableStorage.site s c true true (some v.temporarySchema) v.canCreateTemporary

/-- The TEMP permission and actual temporary schema do not influence
a permanent or unlogged target in an ordinary creation namespace. -/
theorem ordinary_site (st : TableStorage.State) (s : TableNamespace.State) (c : CreateTable)
    (stock : st.builtinNamespace = true) (bare : c.schema = none)
    (regular : c.options.persistence ≠ .temporary) (outside : st.tempSchema ≠ some s.creationSchema) :
    st.site s c = TableStorage.site s c true true none false := by
  have notTemp : (c.options.persistence == .temporary) = false := by
    cases h : c.options.persistence <;> first | rfl | exact (regular h).elim
  have different : (st.tempSchema == some s.creationSchema) = false := by simp [outside]
  simp [TableStorage.State.site,TableStorage.site,bare,stock,notTemp,different]

theorem active_site (v : ViewDefinitionContract.State) (st : TableStorage.State) (s : TableNamespace.State) (c : CreateTable)
    (stock : st.builtinNamespace = true) (bare : c.schema = none)
    (activeSchema : st.tempSchema = some v.temporarySchema)
    (permission : st.tempPrivilege = v.canCreateTemporary) :
    st.site s c = TableStorage.site s c true true (some v.temporarySchema) v.canCreateTemporary := by
  simp [TableStorage.State.site,bare,stock,activeSchema,permission]

/-- Only physical persistence and WITHOUT OIDS are erased here. Column
definitions must be plain stock fields. No method, tablespace, LIKE,
inheritance or other storage option is erased. -/
def heap? (c : CreateTable) (target : Name) : Option CreateTable := do
  let o := c.options
  guard (o == { persistence := o.persistence, withoutOids := o.withoutOids,
                declarations := o.declarations } &&
    o.declarations.all (fun d => d matches .column _ []))
  let plain ← ({c with schema := none, options := {declarations := o.declarations}} :
    CreateTable).compactDefinition?
  guard (indexDestination plain)
  return {plain with schema := some target}

def obstacleCode : TableStorage.Obstruction → String
  | .occupied => "ddl.occupied"
  | .declaration _ => "ddl.declaration"
  | .permanentCommit => "ddl.permanent_commit"
  | .repeatedColumn => "ddl.repeated_column"

inductive Decision (p : Profile) (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (x : Site) where
  | denied (e : TableStorage.Error) (code : String)
      (failed : opening tables s c x = .error e)
      (known : TableStorage.rejectionState e = some code) (early : e ≠ .defaultConflict)
  | skipped (guarded : c.ifNotExists = true) (skip : opening tables s c x = .ok none)
  | blocked (target : Name) (issue : TableStorage.Obstruction)
      (reached : opening tables s c x = .ok (some target))
      (failure : TableStorage.obstruction tables s c x target = some issue)
  | duplicate (target : Name) (plain : CreateTable)
      (reached : opening tables s c x = .ok (some target)) (fields : heap? c target = some plain)
      (conflict : SchemaCreate.applyCreate tables s plain (if x.temp then some target else none) =
        .error .duplicate)
  | created (target : Name) (plain : CreateTable) (ts : Catalog) (ns : TableNamespace.State)
      (reached : opening tables s c x = .ok (some target)) (fields : heap? c target = some plain)
      (step : SchemaCreate.applyCreate tables s plain (if x.temp then some target else none) = .ok (ts,ns))
      (post : TableNamespace.wellFormed ns = true ∧ TableNamespace.compatible ns ts = true)
      (out : WellFormedEnvironment ts [] ∧ CollationEnvironment p ts)

structure Certificate (p : Profile) (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (source : String) where
  views : Option ViewDefinitionContract.State
  decoded : ViewDefinitionContract.decode source = .ok views
  legal : TableNamespace.wellFormed s = true ∧ TableNamespace.compatible s tables = true
  env : WellFormedEnvironment tables [] ∧ CollationEnvironment p tables
  x : Site
  placed : placement? s tables c views = some x
  result : Decision p tables s c x

/-- The full storage certificate of a skipped command keeps the original
catalog, namespace and storage. It needs no facts about the heap method,
the referenced type's attributes or the parent tree. -/
theorem Certificate.skip_complete (cert : Certificate p tables s c source)
    {st : TableStorage.State} (coherent : st.coherent s tables = true)
    (agree : st.site s c = cert.x) (guarded : c.ifNotExists = true)
    (skipped : opening tables s c cert.x = .ok none) :
    Nonempty (TableStorage.Certificate p tables [] s st c) :=
  ⟨⟨⟨tables,s,st⟩,⟨rfl,coherent,cert.legal⟩,cert.env,.skip guarded,
    (by simp [TableStorage.parentsRegistered,TableStorage.parents,guarded]),
    (by simp [TableStorage.copiesResolved,TableStorage.copyRequests,guarded]),
    (by simp [TableStorage.foreignKeysInstalled,guarded,agree,skipped,Except.toOption]),
    (by intro t h; rw [agree,skipped] at h; cases h),
    TableStorage.skip_on_every_completion agree skipped,coherent,
    ⟨cert.legal.1,cert.legal.2,cert.env⟩⟩⟩

/-- An opening error supplies the same SQLSTATE in the full judgment. -/
theorem Certificate.error_complete (cert : Certificate p tables s c source)
    {st : TableStorage.State} (coherent : st.coherent s tables = true)
    (agree : st.site s c = cert.x) (failed : opening tables s c cert.x = .error e)
    (known : TableStorage.rejectionState e = some code) (early : e ≠ .defaultConflict) :
    TableStorage.Refuted p tables [] s st c code :=
  ⟨⟨rfl,coherent,cert.legal⟩,cert.env,
    ⟨e,TableStorage.error_on_every_completion agree failed known early,known⟩⟩

def inspect? (p : Profile) (tables : Catalog) (s : TableNamespace.State)
    (c : CreateTable) (source : String) : Option (Certificate p tables s c source) := do
  let obj ← (Lean.Json.parse source >>= Lean.Json.getObj?).toOption
  guard (obj.contains "tables" && obj.contains "tableNamespace" &&
    obj.toList.all fun (k,v) => ["tables","tableNamespace","viewDefinitions"].contains k ||
      (k == "rawModeVariables" && v == Lean.Json.arr #[]))
  let ⟨views,decoded⟩ : { v // ViewDefinitionContract.decode source = .ok v } ←
    match h : ViewDefinitionContract.decode source with
    | .ok v => some ⟨v,h⟩
    | _ => none
  let ⟨env⟩ ← (checkEnvironment p tables []).toOption
  if legal : TableNamespace.wellFormed s = true ∧ TableNamespace.compatible s tables = true then
    let ⟨x,placed⟩ : { x // placement? s tables c views = some x } ←
      match h : placement? s tables c views with
      | some x => some ⟨x,h⟩
      | none => none
    let result : Decision p tables s c x ← match h : opening tables s c x with
      | .error e => do
        if early : e ≠ .defaultConflict then
          match known : TableStorage.rejectionState e with
          | none => none
          | some code => some (.denied e code h known early)
        else none
      | .ok none => if guarded : c.ifNotExists then some (.skipped guarded h) else none
      | .ok (some target) => do
        match fields : heap? c target with
        | none =>
          match bad : TableStorage.obstruction tables s c x target with
          | none => none
          | some issue => some (.blocked target issue h bad)
        | some plain =>
          match step : SchemaCreate.applyCreate tables s plain (if x.temp then some target else none) with
          | .error .duplicate => some (.duplicate target plain h fields step)
          | .error _ => none
          | .ok (ts,ns) => do
            if post : TableNamespace.wellFormed ns = true ∧ TableNamespace.compatible ns ts = true then
              let ⟨out⟩ ← (checkEnvironment p ts []).toOption
              some (.created target plain ts ns h fields step post ⟨out.wellFormed,out.collations⟩)
            else none
    return ⟨views,decoded,legal,⟨env.wellFormed,env.collations⟩,x,placed,result⟩
  none

end SQLean.DDLContract.CreationLookup
