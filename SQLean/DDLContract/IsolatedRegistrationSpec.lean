import SQLean.DDLContract.IsolatedCreateSpec

/-! PostgreSQL 16.15 registration of a standalone declaration. This is
the empty destination case. Preserve the storage result separately from
a compact heap catalog so a later write cannot discard physical rules. -/
namespace SQLean.DDLContract.IsolatedRegistration
open Advanced SelectContract TableStorage

def profileName := "sqlean-pg16-isolated-registration-v0.1"

/-- Internal labels parameterize the existing storage judgment. No
explicit schema or catalog references can bind to these labels. -/
def destination (c : CreateTable) := IsolatedCreate.target c

def stock := IsolatedCreate.stockNames ++ ["timetz","timestamptz","timestamp","time","jsonb"]

def names (c : CreateTable) : TableNamespace.State :=
  {IsolatedCreate.inventory [] c with types := stock.map ("pg_catalog",·)}

private def fieldType (t : DataType) : Bool :=
  IsolatedCreate.plainType t || (serialType t).isSome || match t.name with
  | .named ns n => ns.all (· == "pg_catalog") && ["timetz","timestamptz"].contains n && t.modifiers.isEmpty
  | .time | .timeTZ | .timestamp | .timestampTZ | .jsonb | .array .int | .array .text => t.modifiers.isEmpty
  | .numeric => decide (DataTypeWellFormed t)
  | _ => false

private def value : Advanced.Expr → Bool
  | .null | .literal _ | .unary .neg (.literal (.int _)) => true
  | _ => false

private def rule (r : TableRule) : Bool :=
  match r.clause with
  | .key _ _ _ idx => idx == {} && r.name.all exactName
  | .check _ => r.name.all exactName && r.attributes.isEmpty
  | .keyAttributes | .generated _ true | .identity .. | .nullable false => true
  | .defaultValue e => value e
  | .collate ["C"] | .collate ["POSIX"] | .collate ["default"] => true
  | _ => false

private def setting (n : Name) := ["fillfactor","autovacuum_enabled"].contains n

private def plainKey (k : WrittenPartitionKey) : Bool :=
  -- An explicit schema in a cast to the new row type would need the
  -- caller's physical namespace, even for a single table.
  !(k.expr matches .cast _ ⟨.named (some _) _,_⟩)

def eligible (c : CreateTable) : Bool :=
  let o := c.options
  !c.ifNotExists && c.schema.isNone && exactName c.name && !c.name.startsWith "pg_" &&
    !stock.contains c.name && !c.columns.isEmpty &&
    o == { persistence := o.persistence, onCommit := o.onCommit, partitionBy := o.partitionBy,
           declarations := o.declarations, storage := o.storage, writtenStorage := o.writtenStorage } &&
    (o.onCommit.isNone || o.persistence == .temporary) &&
    o.storage.all (fun kv => setting kv.1) &&
    o.writtenStorage.all (fun x => match x.name with | [k] => setting k | _ => false) &&
    o.partitionBy.all (fun (_,ks) => ks.all plainKey && o.persistence != .unlogged) &&
    c.columns.all (fun col => fieldType col.type && col.nullable != some true && col.defaultValue.all value) &&
    o.declarations.all (fun
      | .column _ rs => rs.all rule
      | .key _ => true
      | .rule r => rule r
      | _ => false)

/-- Each partition column must occur among the actual members of every
primary and unique key. A partition expression cannot meet that condition
even if an index happens to include all its input columns. -/
def CoversKey (t : CatalogTable) (k : PartitionKey) : Prop :=
  if k.attnum = 0 then k.expression ≠ [] ∧ t.namedKeys = []
  else k.expression = [] ∧ ∃ col ∈ t.columns.map Column.name,
    (t.columns.map Column.name)[k.attnum - 1]? = some col ∧ ∀ idx ∈ t.namedKeys, col ∈ idx.2

instance (t : CatalogTable) (k : PartitionKey) : Decidable (CoversKey t k) := by
  unfold CoversKey
  split <;> infer_instance

def Partition (c : CreateTable) (t : CatalogTable) (props : Properties) : Prop :=
  match c.options.partitionBy, props.partition with
  | none,none => True
  | some (method,written),some (registered,keys) =>
    registered = method.toLower ∧ keys.length = written.length ∧
      0 < keys.length ∧ keys.length ≤ 32 ∧ ∀ k ∈ keys, CoversKey t k
  | _,_ => False

instance (c : CreateTable) (t : CatalogTable) (props : Properties) :
    Decidable (Partition c t props) := by
  unfold Partition
  split <;> infer_instance

/-- The automatic default names its own sequence in the same schema,
including embedded quote doubling in either identifier. -/
def serialDefault (t : CatalogTable) (seq : OwnedSequence) : Advanced.Expr :=
  let quote := fun (n : String) => "\"" ++ n.replace "\"" "\"\"" ++ "\""
  let ref := quote (t.schema.getD "") ++ "." ++ quote seq.name
  let arg := Advanced.Expr.cast (.literal (.text ref)) ⟨.named (some "pg_catalog") "regclass",[]⟩
  .call ["pg_catalog","nextval"] [arg]

/-- An owned sequence is local to exactly one nonnullable column. Serial
uses an automatic dependency and a column default. Identity instead uses
an internal dependency and its own ALWAYS or BY DEFAULT attribute. -/
def Owns (t : CatalogTable) (props : Properties) (seq : OwnedSequence) : Prop :=
  seq.column ∈ (t.columns.filter (·.nullable == some false)).map Column.name ∧
    ((seq.dependency = "a" ∧ seq.column ∈
        (t.columns.filter (·.defaultValue == some (serialDefault t seq))).map Column.name) ∨
     (seq.dependency = "i" ∧ ∃ a ∈ props.attributes,
        a.column = seq.column ∧ a.identity ∈ [some "a",some "d"]))

instance (t : CatalogTable) (p : Properties) (s : OwnedSequence) : Decidable (Owns t p s) := by
  unfold Owns
  infer_instance

def labels (t : CatalogTable) (p : Properties) :=
  p.sequences.map OwnedSequence.name ++ [t.name] ++ t.namedKeys.map Prod.fst

def Registered (c : CreateTable) (t : CatalogTable) (row : Stored)
    (ns : TableNamespace.State) : Prop :=
  let props := row.properties
  t.name = c.name ∧ t.schema = some (destination c) ∧ t.exposeUnqualified = true ∧
    IsolatedCreate.attributes row = IsolatedCreate.attributes (IsolatedCreate.heap c) ∧
    indexesKnown t = true ∧
    ns.relations = (labels t props).map (destination c,·) ∧
    ns.types = (names c).types ++ [(destination c,c.name),(destination c,"_" ++ c.name)] ∧
    (props.sequences.map OwnedSequence.column).Nodup ∧
    (∀ seq ∈ props.sequences, Owns t props seq) ∧ Partition c t props

instance (c : CreateTable) (t : CatalogTable) (row : Stored)
    (ns : TableNamespace.State) : Decidable (Registered c t row ns) := by
  unfold Registered
  infer_instance

structure Certificate (c : CreateTable) where
  admitted : eligible c = true
  storage : TableStorage.Certificate .basicV37 [] [] (names c) (IsolatedCreate.storage c) c
  table : CatalogTable
  row : Stored
  allocated : storage.result.tables = [table]
  placed : storage.result.storage.stored = [row]
  installed : Registered c table row storage.result.namespaceState

/-- Even if reached from two modes of the CLI, the registration of a
fixed declaration determines a unique logical and physical row. -/
theorem Certificate.unique (a b : Certificate c) : a.table = b.table ∧ a.row = b.row := by
  have same := Except.ok.inj (a.storage.transition.symm.trans b.storage.transition)
  have t := a.allocated
  have r := a.placed
  rw [same,b.allocated] at t
  rw [same,b.placed] at r
  exact ⟨(List.cons.inj t).1.symm,(List.cons.inj r).1.symm⟩

theorem Certificate.sequenceOwner (a : Certificate c) (seq : OwnedSequence)
    (stored : seq ∈ a.row.properties.sequences) : Owns a.table a.row.properties seq := by
  obtain ⟨_,_,_,_,_,_,_,_,owners,_⟩ := a.installed
  exact owners seq stored

theorem Certificate.keyCovered (a : Certificate c)
    (parts : a.row.properties.partition = some (method,keys)) (key : PartitionKey)
    (mem : key ∈ keys) : CoversKey a.table key := by
  obtain ⟨_,_,_,_,_,_,_,_,_,aligned⟩ := a.installed
  cases written : c.options.partitionBy with
  | none => simp [Partition,written,parts] at aligned
  | some pair =>
    obtain ⟨strategy,entries⟩ := pair
    simp only [Partition,written,parts] at aligned
    exact aligned.2.2.2.2 key mem

theorem Certificate.expressionNoUnique (a : Certificate c)
    (parts : a.row.properties.partition = some (method,keys)) (key : PartitionKey)
    (mem : key ∈ keys) (expr : key.attnum = 0) : a.table.namedKeys = [] := by
  have covered := a.keyCovered parts key mem
  simp [CoversKey,expr] at covered
  exact covered.2

end SQLean.DDLContract.IsolatedRegistration
