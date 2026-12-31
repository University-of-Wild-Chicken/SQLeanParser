import SQLean.AdvancedPretty
import SQLean.IndexDefinitionContract.Checker
import SQLean.IndexDefinitionContract.Json
import SQLean.SuppliedCreationCatalog

/-! Named, nonunique indexes on ordinary public heaps. The supplied
namespace contains only the tables and their registered constraint indexes.
The result is a definition, independent of the database's actual name or
the name and privilege inventory of its default tablespace. -/
namespace SQLean.SuppliedIndexDefinition
open Advanced SuppliedCreationCatalog
open Lean (Json toJson)

def profileName := "sqlean-pg16-supplied-index-definition-v0.1"

def conditions := [
  "The public namespace contains exactly the supplied ordinary permanent heaps and their named constraint indexes. Columns are in physical order without dropped attributes. There are no descendants, partitions, temporary shadows or other competing relations.",
  "PostgreSQL 16.15 uses stock pg_catalog lookup before public, including built-in operators, access methods, classes and collations. The owner may create the index in public in this transaction. The effective tablespace is the database default.",
  "The definition assumes fresh creation, including for IF NOT EXISTS. Stored data, locks, event hooks, concurrent DDL and physical allocation are external. No object identifiers or successor catalog are supplied."]

def request? : Advanced.Statement → Option CreateIndexDefinition
  | .createIndex c => some (IndexDefinitionContract.columnDefinition c)
  | .indexDefinition c => some c
  | _ => none

private def columnType (t : CatalogTable) (n : Name) : Option SelectContract.ScalarType := do
  let field ← t.columns.find? (·.name == n)
  SelectContract.concreteType field.type

private def directKey (t : CatalogTable) (k : WrittenIndexKey) : Bool := Id.run do
  let .column n := k.term | return false
  let some ty := columnType t n | return false
  let some cls := IndexContract.defaultClass ty | return false
  return (ty == .int32 || ty == .name) && k.parameters.isEmpty && k.collation.isNone &&
    k.descending.isNone && k.nullsFirst.isNone &&
    k.opclass.all (fun ns => ns == [cls] || ns == ["pg_catalog",cls])

private def comparison (t : CatalogTable) (op : BinOp) (lhs rhs : Advanced.Expr) : Bool := Id.run do
  unless (op matches .eq | .ne | .lt | .le | .gt | .ge) do return false
  let .column q n none := lhs | return false
  unless q.all (· == t.name) do return false
  match columnType t n,rhs with
  | some .int32,.literal (.int i) => return decide (i ≤ 2147483647)
  | some .name,.literal (.text s) => return decide (s.utf8ByteSize ≤ 63)
  | _,_ => return false

private def predicate (t : CatalogTable) : Nat → Advanced.Expr → Bool
  | f+1,.binary .and a b | f+1,.binary .or a b => predicate t f a && predicate t f b
  | _+1,.binary op a b => comparison t op a b
  | _,_ => false

private def storage : List IndexParameter → Bool
  | [] => true
  | [⟨none,"fillfactor",some (.numeric s)⟩] => s.toNat?.any (fun n => toString n == s)
  | _ => false

def supported (s : Snapshot) (c : CreateIndexDefinition) : Bool := Id.run do
  let [t] := s.catalog.filter (IndexContract.matchesTarget (IndexDefinitionContract.intent c))
    | return false
  return c.name.isSome && !c.unique && !c.concurrently && c.target.inheritance == .descendants &&
    c.target.schema.all (· == "public") && c.tablespace.isNone && c.includes.isEmpty &&
    c.nullsNotDistinct.isNone && ["btree","hash"].contains (c.method.getD "btree") &&
    c.keys.all (directKey t) && storage c.storage && c.predicate.all (predicate t 64)

def fresh : IndexContract.State := ⟨[],[]⟩

/-- A representative for computing a candidate. Neither label can be
referenced by a submitted command or appear in its projected definition.
The public proof below quantifies over every admissible actual layout. -/
private def representative : IndexDefinitionContract.Layout :=
  ⟨"<database>","<default>","<default>",[⟨"<default>",false⟩]⟩

open IndexDefinitionContract in
def ValidAt (s : Snapshot) (c : CreateIndexDefinition) (e : Entry) (actual : Layout) : Prop :=
  ∃ w : IndexDefinitionContract.Certificate .basicV37 s.catalog (some fresh) (some actual) c,
    w.entry = e ∧ w.created = true

open IndexDefinitionContract in
private theorem transport (s : Snapshot) (c : CreateIndexDefinition)
    (w : IndexDefinitionContract.Certificate .basicV37 s.catalog (some fresh) (some representative) c)
    (created : w.created = true) (localDB : c.target.database = none)
    (defaultSpace : physicalSpace w.config c = .ok none)
    (actual : Layout) (legal : legalLayout actual = true)
    (placement : physicalSpace actual c = .ok none) : ValidAt s c w.entry actual := by
  have prepEq : prep actual c = prep w.config c := by
    simp only [prep, localDB, Option.all, defaultSpace, placement]
  have compiled : compile .basicV37 s.catalog w.before actual w.table c w.output = .ok w.entry := by
    rw [← w.descriptor]
    simp only [compile, defaultSpace, placement]
  let moved : IndexDefinitionContract.Certificate .basicV37 s.catalog (some fresh) (some actual) c :=
    {before := w.before, config := actual, supplied := ⟨w.supplied.1,rfl⟩,
     inventory := w.inventory, configuration := legal, environment := w.environment,
     table := w.table, target := w.target, prepared := prepEq.trans w.prepared,
     fuel := w.fuel, volatility := w.volatility, scope := w.scope, sourceValid := w.sourceValid,
     output := w.output, types := w.types, entry := w.entry, descriptor := compiled,
     created := w.created, occupied := w.occupied, conditional := w.conditional,
     afterTables := w.afterTables, afterState := w.afterState, successor := w.successor,
     successorInventory := w.successorInventory}
  exact ⟨moved,rfl,created⟩

structure Certificate (schema : String) (stmt : Advanced.Statement) where
  snapshot : Snapshot
  decoded : snapshot? schema = some snapshot
  command : CreateIndexDefinition
  written : request? stmt = some command
  ordinary : supported snapshot command = true
  localDB : command.target.database = none
  entry : IndexDefinitionContract.Entry
  defaultPlacement : entry.tablespace = none
  realizable : ∃ l, IndexDefinitionContract.legalLayout l = true ∧
    IndexDefinitionContract.physicalSpace l command = .ok none
  valid : ∀ l, IndexDefinitionContract.legalLayout l = true →
    IndexDefinitionContract.physicalSpace l command = .ok none → ValidAt snapshot command entry l

def check? (schema : String) (stmt : Advanced.Statement) : Option (Certificate schema stmt) := do
  let some ⟨c,written⟩ := (request? stmt).attach | none
  let some ⟨s,decoded⟩ := (snapshot? schema).attach | none
  if h : c.target.database = none ∧ supported s c = true then
    let w ← (IndexDefinitionContract.check .basicV37 s.catalog (some fresh)
      (some representative) c 1024).toOption
    if ok : w.created = true ∧ w.entry.tablespace = none then
      match hspace : IndexDefinitionContract.physicalSpace w.config c with
      | .ok none =>
        return ⟨s,decoded,c,written,h.2,h.1,w.entry,ok.2,⟨w.config,w.configuration,hspace⟩,
          transport s c w ok.1 h.1 hspace⟩
      | _ => none
  none

def Certificate.report (proof : Certificate schema stmt) : Json :=
  Json.mkObj [("index",toJson proof.entry),("predicate",toJson (proof.command.predicate.map (·.toSql true))),
    ("guarded",toJson proof.command.ifNotExists)]

structure Checked (schema source : String) where
  grammar : PostgresGrammar.Parsed source
  actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none
  statement : Advanced.Statement
  parsed : Advanced.parse source = .ok statement
  proof : Certificate schema statement

def parsePostgreSQL? (schema source : String) : Option (Checked schema source) := do
  let grammar ← (PostgresGrammar.parse source 1000000).toOption
  if actions : PostgresGrammar.ReductionErrors.first grammar.lexical.pieces grammar.grammatical.tree = none then
    match parsed : Advanced.parse source with
    | .ok stmt => return ⟨grammar,actions,stmt,parsed,← check? schema stmt⟩
    | .error _ => none
  else none

end SQLean.SuppliedIndexDefinition
