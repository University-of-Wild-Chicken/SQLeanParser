import SQLean.DDLContract.SchemaCreateSpec
import SQLean.DDLContract.Checker
import Lean.Data.Json

namespace SQLean.DDLContract.SchemaCreate
open Advanced SelectContract
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for TableNamespace.State

def decode (source : String) : Except String (Option TableNamespace.State) := do
  let some j := (← (← Json.parse source).getObj?).get? "tableNamespace" | return none
  let st ← fromJson? j
  unless toJson (st : TableNamespace.State) == j do throw "Unexpected tableNamespace fields"
  return some st

/-- A names-only registration can refute a type lookup. Additional
metadata must go through the checker for the supplied catalog. -/
def namesOnly? (source : String) : Option TableNamespace.State := do
  let fields ← ((← (Json.parse source).toOption).getObj?).toOption
  guard (fields.contains "tableNamespace" && fields.get? "tables" == some (.arr #[]) &&
    fields.toList.all fun (k,v) => k == "tables" || k == "tableNamespace" ||
      (k == "rawModeVariables" && v == .arr #[]))
  let some s ← (decode source).toOption | none
  guard (TableNamespace.wellFormed s && s.searchPath.contains "pg_catalog")
  return s

private def failure : Error → Failure
  | .missingParent => invalid "postgresql.42P01" "No source relation in the registered search path"
  | .missingType => invalid "postgresql.42704" "The declared OF type does not exist"
  | .tableRowType => invalid "postgresql.42809" "A table row type cannot define a typed table"
  | .permanentCommit => invalid "postgresql.42P16" "ON COMMIT requires a temporary table"
  | .lookup => unsupported "ddl.namespace_lookup" "Creation schema is outside the registered namespaces"
  | .privilege => invalid "postgresql.42501" "CREATE privilege is required in the target namespace"
  | .duplicate => invalid "postgresql.42P07" "A relation with this name already exists"
  | .typeConflict => unsupported "ddl.type_collision" "Row or array type allocation needs another name resolution rule"
  | .key => invalid "ddl.key" "Malformed key declaration"
  | .overlap => unsupported "ddl.key_merge" "Equivalent index constraints need PostgreSQL index coalescing"
  | .shape => unsupported "ddl.column_definition" "Expected ordinary columns without stored defaults"
  | .typeClass => unsupported "ddl.key_opclass" "A key column needs a registered default B-tree operator class"
  | .indexName => unsupported "ddl.index_name" "Index name truncation needs PostgreSQL byte-length allocation"
  | .namespace => unsupported "ddl.namespace" "System namespaces or identifier clipping require additional metadata"

def check (p : Profile) (tables : Catalog) (params : SelectContract.ParameterEnv) (s : TableNamespace.State)
    (c : CreateTable) (fuel : Nat) : Except Failure (Certificate p tables params s c) := do
  if fuel == 0 then throw exhausted
  if hp : params = [] then
    if h : TableNamespace.wellFormed s = true ∧ TableNamespace.compatible s tables = true then
      if types : c.columns.all (fun col => (concreteType col.type).isSome) = true then
        let ⟨env⟩ ← checkEnvironment p tables params
        match hs : applyCreate tables s c with
        | .error e => throw (failure e)
        | .ok (after,ns) =>
          let ⟨out⟩ ← checkEnvironment p after params
          if ho : TableNamespace.wellFormed ns = true ∧ TableNamespace.compatible ns after = true then
            return ⟨after,ns,hp,h,⟨env.wellFormed,env.collations⟩,hs,ho,⟨out.wellFormed,out.collations⟩,types⟩
          else throw (unsupported "ddl.namespace_output" "The resulting namespace and table projections disagree")
      else throw (unsupported "ddl.column_type" "A column type requires a catalog-backed declaration rule")
    else throw (invalid "ddl.catalog" "The table catalog and relation visibility inventory disagree")
  else throw (unsupported "ddl.parameters" "CREATE TABLE declarations do not accept query parameters")

def Evidence (p : Profile) (ts : Catalog) (ps : SelectContract.ParameterEnv) (c : CreateTable) :
    Option TableNamespace.State → Type
  | none => DDLContract.Certificate p ts ps (.createTable c)
  | some s => Certificate p ts ps s c

def checkIn (p : Profile) (ts : Catalog) (ps : SelectContract.ParameterEnv) (c : CreateTable) (fuel : Nat) :
    (s : Option TableNamespace.State) → Except Failure (Evidence p ts ps c s)
  | some s => check p ts ps s c fuel
  | none => DDLContract.check p ts ps (.createTable c) fuel

end SQLean.DDLContract.SchemaCreate
