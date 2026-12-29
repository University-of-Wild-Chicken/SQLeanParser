import SQLean.DDLContract.IsolatedRegistrationSpec

/-! Registration in one resolved empty namespace. Keep the written name,
the effective target and the session alias separate. A supplied table
inventory by itself establishes neither schema existence nor privileges. -/
namespace SQLean.DDLContract.StandalonePlacement
open Advanced SelectContract TableStorage

def profileName := "sqlean-pg16-standalone-placement-v0.1"

def temporary (c : CreateTable) :=
  c.options.persistence == .temporary || c.schema == some "pg_temp"

def target (c : CreateTable) : Name :=
  if temporary c then "pg_temp_1" else c.schema.getD "public"

def path (c : CreateTable) :=
  if temporary c then [target c,"pg_catalog"] else ["pg_catalog",target c]

def permitted (c : CreateTable) : Bool :=
  match c.schema with
  | none => true
  | some "pg_temp" => c.options.persistence != .unlogged
  | some ns => exactName ns && ns != "information_schema" && !ns.startsWith "pg_" &&
      c.options.persistence != .temporary

def stock := (IsolatedRegistration.stock ++ plainNominals ++
    ["bit","varbit","name","interval","json","numrange","point"]).eraseDups

def names (c : CreateTable) : TableNamespace.State :=
  { creationSchema := target c, namespaces := path c, searchPath := path c,
    createSchemas := [target c], relations := [], types := stock.map ("pg_catalog",·) }

def storage (c : CreateTable) : State :=
  { IsolatedCreate.storage c with
    schemas := path c, tempPrivilege := temporary c
    tempSchema := if temporary c then some (target c) else none }

private def fieldType (t : DataType) : Bool :=
  IsolatedCreate.plainType t || (serialType t).isSome || match t.name with
  | .named ns n => ns.all (· == "pg_catalog") && t.modifiers.isEmpty &&
      (plainNominals.contains n || ["timetz","timestamptz","numrange","point"].contains n)
  | .array (.named ns n) => ns.all (· == "pg_catalog") && IsolatedCreate.aliases.contains n &&
      t.modifiers.isEmpty
  | .time | .timeTZ | .timestamp | .timestampTZ | .jsonb | .json | .interval | .name |
    .array .int | .array .text | .array .numeric => t.modifiers.isEmpty
  | .numeric | .bit | .varbit => decide (DataTypeWellFormed t)
  | _ => false

/-- Allow the storage judgment to check assignment of a stock expression.
References to sequences outside the declaration are not in this profile. -/
private def value : Advanced.Expr → Bool
  | .null | .literal _ | .decimal _ | .unary .neg (.literal (.int _)) |
    .unary .neg (.decimal _) | .contextValue (.currentTimestamp none) |
    .pgScalar (.bitLiteral false _) [] | .inList .. => true
  | .call ns _ | .cast (.call ns _) _ | .binary _ (.cast (.call ns _) _) _ =>
    ns != ["nextval"] && ns != ["pg_catalog","nextval"]
  | _ => false

private def rule (c : CreateTable) (r : TableRule) : Bool :=
  r.name.all exactName && match r.clause with
  | .key _ _ _ idx => idx == {includes := idx.includes} &&
      idx.includes.all exactName && decide idx.includes.Nodup
  | .references _ ref .. => ref.name == c.name && ref.schema.all (fun ns => c.schema == some ns)
  | .exclude .. => c.options.partitionBy.isNone
  | .check _ => r.attributes.isEmpty || r.attributes == [.noInherit]
  | .keyAttributes | .generated _ true | .identity .. | .nullable false |
    .compression "pglz" | .storage _ => true
  | .defaultValue e => value e
  | .collate ["C"] | .collate ["POSIX"] | .collate ["default"] => true
  | _ => false

private def setting (n : Name) := ["fillfactor","autovacuum_enabled","vacuum_truncate"].contains n

def eligible (c : CreateTable) : Bool :=
  let o := c.options
  !c.ifNotExists && permitted c && exactName c.name && !c.name.startsWith "pg_" &&
    !stock.contains c.name && (!c.columns.isEmpty || o.withoutOids) &&
    o == { persistence := o.persistence, onCommit := o.onCommit, partitionBy := o.partitionBy,
           accessMethod := o.accessMethod, withoutOids := o.withoutOids,
           declarations := o.declarations, storage := o.storage, writtenStorage := o.writtenStorage } &&
    o.accessMethod.all (· == "heap") && (o.onCommit.isNone || temporary c) &&
    o.storage.all (fun kv => setting kv.1) &&
    o.writtenStorage.all (fun x => match x.name with | [k] => setting k | _ => false) &&
    o.partitionBy.all (fun (_,ks) => o.persistence != .unlogged &&
      ks.all (fun k => !(k.expr matches .cast _ ⟨.named (some _) _,_⟩))) &&
    c.columns.all (fun col => fieldType col.type && col.nullable != some true && col.defaultValue.all value) &&
    o.declarations.all (fun
      | .column _ rs => rs.all (rule c)
      | .key _ => true
      | .rule r => rule c r
      | _ => false)

def heap (c : CreateTable) : Stored :=
  { IsolatedCreate.heap c with
    id := (target c,c.name)
    persistence := if temporary c then "t" else (IsolatedCreate.heap c).persistence }

/-- The actual precondition needed for a fresh registration. This includes
the selected path and a writable target. Neither follows from an empty
list of tables. -/
def Ready (c : CreateTable) (s : TableNamespace.State) (st : State) : Prop :=
  s.searchPath = path c ∧ target c ∈ s.createSchemas ∧ target c ∈ s.namespaces ∧ target c ∈ st.schemas ∧
    (opening [] s c (st.site s c)).toOption = some (some (target c))

instance (c : CreateTable) (s : TableNamespace.State) (st : State) : Decidable (Ready c s st) := by
  unfold Ready
  infer_instance

theorem Ready.existsInStorage (ok : Ready c s st) : target c ∈ st.schemas :=
  ok.2.2.2.1

def Local (t : CatalogTable) (r : Stored) (f : ForeignKeyDetails) : Prop :=
  f.target = r.id ∧ f.referencedColumns.Nodup ∧
    (∀ ct ∈ r.properties.constraints, ct.name = f.referencedIndex → ct.deferrable = false) ∧
    ∃ keys ∈ t.namedKeys, keys.1 = f.referencedIndex ∧
      keys.2.length = f.referencedColumns.length ∧ ∀ k ∈ keys.2, k ∈ f.referencedColumns

instance (t : CatalogTable) (r : Stored) (f : ForeignKeyDetails) : Decidable (Local t r f) := by
  unfold Local
  infer_instance

/-- Each EXCLUDE constraint allocates a physical index, independently of
the unique and primary keys exposed for column and foreign-key lookup. -/
def relationLabels (t : CatalogTable) (p : Properties) : List Name :=
  (p.constraints.filter (·.kind == "x")).map (·.name) ++ IsolatedRegistration.labels t p

def Registered (c : CreateTable) (t : CatalogTable) (r : Stored) (ns : TableNamespace.State) : Prop :=
  let p := r.properties
  t.name = c.name ∧ t.schema = some (target c) ∧ t.exposeUnqualified = true ∧
    IsolatedCreate.attributes r = IsolatedCreate.attributes (heap c) ∧ indexesKnown t = true ∧
    ns.relations = (relationLabels t p).map (target c,·) ∧
    ns.types = (names c).types ++ [(target c,c.name),(target c,"_" ++ c.name)] ∧
    (p.sequences.map OwnedSequence.column).Nodup ∧
    (∀ seq ∈ p.sequences, IsolatedRegistration.Owns t p seq) ∧
    IsolatedRegistration.Partition c t p ∧
    ∀ ct ∈ p.constraints, ∀ f ∈ ct.foreignKey.toList, Local t r f

instance (c : CreateTable) (t : CatalogTable) (r : Stored) (ns : TableNamespace.State) :
    Decidable (Registered c t r ns) := by
  unfold Registered
  infer_instance

structure Certificate (c : CreateTable) where
  admitted : eligible c = true
  schema : permitted c = true
  opened : Ready c (names c) (storage c)
  step : TableStorage.Certificate .basicV37 [] [] (names c) (storage c) c
  table : CatalogTable
  row : Stored
  allocated : step.result.tables = [table]
  placed : step.result.storage.stored = [row]
  installed : Registered c table row step.result.namespaceState

theorem Certificate.exclusionIndex (a : Certificate c)
    (stored : ct ∈ a.row.properties.constraints) (kind : ct.kind = "x") :
    (target c,ct.name) ∈ a.step.result.namespaceState.relations := by
  have names := a.installed.2.2.2.2.2.1
  rw [names]
  exact List.mem_map.mpr ⟨ct.name, List.mem_append_left _
    (List.mem_map.mpr ⟨ct,List.mem_filter.mpr ⟨stored,by simp [kind]⟩,rfl⟩), rfl⟩

theorem Certificate.unique (a b : Certificate c) : a.table = b.table ∧ a.row = b.row := by
  have same := Except.ok.inj (a.step.transition.symm.trans b.step.transition)
  have t := a.allocated
  have r := a.placed
  rw [same,b.allocated] at t
  rw [same,b.placed] at r
  exact ⟨(List.cons.inj t).1.symm,(List.cons.inj r).1.symm⟩

theorem Certificate.bound (a : Certificate c) (written : c.schema = some ns)
    (ordinary : ns ≠ "pg_temp") : target c = ns := by
  have ok := a.schema
  simp [permitted,written] at ok
  have clear : (c.options.persistence == TablePersistence.temporary) = false := by
    simpa [bne] using ok.2
  simp [target,temporary,written,ordinary,clear]

theorem Certificate.qualified (a : Certificate c) (written : c.schema = some ns)
    (ordinary : ns ≠ "pg_temp") :
    a.table.schema = some ns ∧ ns ∈ (names c).createSchemas := by
  have eq := a.bound written ordinary
  exact ⟨a.installed.2.1.trans (congrArg some eq),eq ▸ a.opened.2.1⟩

/-- A conditional registration cannot be applied to a state in which
the named destination is absent, regardless of the other schemas. -/
theorem Certificate.requiresSchema {st : State} (a : Certificate c) (written : c.schema = some ns)
    (ordinary : ns ≠ "pg_temp") (absent : ns ∉ st.schemas) : ¬ Ready c s st := by
  intro ok
  exact absent ((a.bound written ordinary) ▸ ok.existsInStorage)

theorem Certificate.sequenceOwner (a : Certificate c) (seq : OwnedSequence)
    (stored : seq ∈ a.row.properties.sequences) :
    IsolatedRegistration.Owns a.table a.row.properties seq := by
  obtain ⟨_,_,_,_,_,_,_,_,owners,_⟩ := a.installed
  exact owners seq stored

theorem Certificate.selfReference (a : Certificate c)
    (stored : ct ∈ a.row.properties.constraints) (attached : ct.foreignKey = some f) :
    Local a.table a.row f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,localKeys⟩ := a.installed
  exact localKeys ct stored f (by simp [attached])

end SQLean.DDLContract.StandalonePlacement
