import SQLean.DDLContract.Spec

/-! Ordinary persistent views in a declared user namespace with public as the
unqualified search path. Existing regular views are inventoried separately
from base tables. Their definitions and dependencies are external. -/
namespace SQLean.ViewContract
open Advanced SelectContract

def profileName := "sqlean-pg16-view-v0.1"

structure ViewName where
  schema : Name := "public"
  name : Name
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Catalog := List ViewName

def target (schema : Option Name) (name : Name) : ViewName := ⟨schema.getD "public", name⟩

def ordinaryName (v : ViewName) : Bool :=
  DDLContract.exactName v.schema && DDLContract.exactName v.name &&
    !v.schema.startsWith "pg_" && v.schema != "information_schema"

/-- The input profile assigns legacy unqualified base-table records to public. -/
def queryCatalog (tables : Advanced.Catalog) : Advanced.Catalog :=
  tables.map fun t => {t with schema := some (t.schema.getD "public")}

def baseObject (tables : Advanced.Catalog) (v : ViewName) : Bool :=
  tables.any (fun t => t.schema.getD "public" == v.schema &&
    (t.name == v.name || t.namedKeys.any (fun key => key.1 == v.name)))

def inventoryValid (tables : Advanced.Catalog) (views : Catalog) : Bool :=
  views.all (fun v => ordinaryName v && !baseObject tables v) && decide views.Nodup &&
  tables.all fun t => ordinaryName (target t.schema t.name) &&
    t.exposeUnqualified == (t.schema.getD "public" == "public") && DDLContract.indexesKnown t

/-- View attributes in pg_attribute have no NOT NULL constraint. The query
derivation separately retains its more precise expression nullability. -/
def viewColumns (aliases : List Name) (output : List OutputColumn) : List OutputColumn :=
  (renameOutput aliases output).map fun c => {c with type.nullable := true}

def ColumnsValid (aliases : List Name) (output : List OutputColumn) : Prop :=
  aliases.length ≤ output.length ∧ output.length ≤ 1600 ∧
    (viewColumns aliases output).all (fun c =>
      DDLContract.exactName c.name && c.type.base.arrayElement != .catalogAtom .anonymousRecord && (!c.type.base.collatable || c.collation.isSome)) = true ∧
    ((viewColumns aliases output).map (·.name)).Nodup
instance (aliases : List Name) (output : List OutputColumn) : Decidable (ColumnsValid aliases output) := by
  unfold ColumnsValid
  infer_instance

inductive Valid (profile : Profile) (tables : Advanced.Catalog) (views : Catalog) :
    ViewStatement → Option (List OutputColumn) → Catalog → Prop where
  | create (nameValid : ordinaryName (target schema name) = true)
      (available : baseObject tables (target schema name) = false ∧ views.contains (target schema name) = false)
      (query : SelectValid profile (queryCatalog tables) [] q output)
      (columns : ColumnsValid aliases output) :
      Valid profile tables views (.create schema name aliases q) (some (viewColumns aliases output))
        (views ++ [target schema name])
  | drop (nameValid : ordinaryName (target schema name) = true)
      (regular : baseObject tables (target schema name) = false)
      (existsOrOptional : views.contains (target schema name) = true ∨ ifExists = true) :
      Valid profile tables views (.drop schema name ifExists cascade) none
        (views.erase (target schema name))

structure Certificate (profile : Profile) (tables : Advanced.Catalog) (views : Catalog) (cmd : ViewStatement) where
  columns : Option (List OutputColumn)
  after : Catalog
  inventory : inventoryValid tables views = true
  environment : WellFormedEnvironment (queryCatalog tables) []
  collations : CollationEnvironment profile (queryCatalog tables)
  supported : SupportedEnvironment (queryCatalog tables) []
  valid : Valid profile tables views cmd columns after

end SQLean.ViewContract
