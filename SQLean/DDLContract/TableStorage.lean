import SQLean.DDLContract.TableStorageSpec
import SQLean.DDLContract.SchemaCreate

namespace SQLean.DDLContract.TableStorage
open Advanced SelectContract
open Lean (Json toJson)
deriving instance Lean.FromJson, Lean.ToJson for PartitionKey, AttributeSetting, OwnedSequence, ConstraintIndex, ForeignKeyDetails
deriving instance Lean.FromJson for StoredConstraint

instance : Lean.ToJson StoredConstraint where
  toJson c := Json.mkObj ([("name",toJson c.name),("kind",toJson c.kind),("deferrable",toJson c.deferrable),
    ("deferred",toJson c.deferred),("noInherit",toJson c.noInherit),("definition",toJson c.definition)] ++
    c.index.toList.map (fun i => ("index",toJson i)) ++ c.foreignKey.toList.map (fun fk => ("foreignKey",toJson fk)))

deriving instance Lean.FromJson, Lean.ToJson for Bound
deriving instance Lean.FromJson for Properties
instance : Lean.ToJson Properties where
  toJson p := Json.mkObj ([("bound",toJson p.bound),("partition",toJson p.partition),("attributes",toJson p.attributes),
    ("constraints",toJson p.constraints),("sequences",toJson p.sequences),("options",toJson p.options)] ++
    p.toastOptions.toList.map (fun opts => ("toastOptions",toJson opts)))

deriving instance Lean.FromJson, Lean.ToJson for CompositeShape, Stored
deriving instance Lean.FromJson for State
instance : Lean.ToJson State where
  toJson st := Json.mkObj ([
    ("schemas",toJson st.schemas),("tempSchema",toJson st.tempSchema),("tempPrivilege",toJson st.tempPrivilege),
    ("builtinNamespace",toJson st.builtinNamespace),("accessMethods",toJson st.accessMethods),
    ("tablespaces",toJson st.tablespaces),("simpleParents",toJson st.simpleParents),
    ("partitionTrees",toJson st.partitionTrees),("compositeTypes",toJson st.compositeTypes),
    ("stored",toJson st.stored)] ++ st.indexAccessMethods.toList.map (fun ms => ("indexAccessMethods",toJson ms)) ++
    st.collations.toList.map (fun cs => ("collations",toJson cs)))

def profileName := "sqlean-pg16-table-storage-v0.1"
def decode (source : String) : Except String (Option State) := do
  let raw ← Json.parse source
  let .ok fields := raw.getObjVal? "tableStorage" | return none
  let state : State ← Lean.fromJson? fields
  unless toJson state == fields do throw "Missing or unmodeled table storage facts"
  return some state

def error : Error → Failure
  | .constraintAction code => invalid ("postgresql." ++ code) "PostgreSQL rejects the written table constraint or bound"
  | .namespace => invalid "postgresql.3F000" "Schema does not exist"
  | .permission => invalid "postgresql.42501" "Creating this relation requires additional privilege"
  | .missingType => invalid "postgresql.42704" "Type does not exist in the registered namespace"
  | .missingParent => invalid "postgresql.42P01" "Source relation does not exist in the registered namespace"
  | .badStrategy => invalid "postgresql.22023" "Unrecognized partitioning strategy"
  | .badCommit => invalid "postgresql.42P16" "ON COMMIT requires a temporary table"
  | .missingMethod => invalid "postgresql.42704" "Table access method does not exist"
  | .missingSpace => invalid "postgresql.42704" "Tablespace does not exist"
  | .storageOption => invalid "postgresql.22023" "Unrecognized heap storage option"
  | .ordinary .duplicate => invalid "postgresql.42P07" "Relation already exists"
  | .ordinary .privilege => invalid "postgresql.42501" "Missing schema creation privilege"
  | _ => unsupported "ddl.table_storage" "This table needs additional source, key, type or storage rules"

inductive Decision (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv)
    (s : TableNamespace.State) (st : State) (c : CreateTable) where
  | certified (proof : Certificate p tables ps s st c)
  | refuted (code : String) (proof : Refuted p tables ps s st c code)

def analyze (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv) (s : TableNamespace.State)
    (st : State) (c : CreateTable) : Except Failure (Decision p tables ps s st c) := do
  if h : ps = [] ∧ st.coherent s tables ∧ TableNamespace.wellFormed s ∧ TableNamespace.compatible s tables then
    if env : WellFormedEnvironment tables ps ∧ CollationEnvironment p tables then
      match transition : apply tables s st c with
      | .error detail =>
        match code : rejectionState detail with
        | some n => return .refuted n ⟨h,env,detail,transition,code⟩
        | none => throw (error detail)
      | .ok result =>
        if out : TableNamespace.wellFormed result.namespaceState ∧ TableNamespace.compatible result.namespaceState result.tables ∧
            WellFormedEnvironment result.tables ps ∧ CollationEnvironment p result.tables then
          if coherent : result.storage.coherent result.namespaceState result.tables then
              return .certified ⟨result,h,env,transition,coherent,out⟩
            else throw (error .unsupported)
        else throw (error .unsupported)
    else throw (error .unsupported)
  else throw (error .unsupported)

def check (p : Profile) (tables : Catalog) (ps : SelectContract.ParameterEnv) (s : TableNamespace.State)
    (st : State) (c : CreateTable) : Except Failure (Certificate p tables ps s st c) := do
  match ← analyze p tables ps s st c with
  | .certified proof => return proof
  | .refuted code _ => throw (invalid ("postgresql." ++ code) "CREATE TABLE fails a registered PostgreSQL catalog or definition rule")
private def specialWrite (r : Stored) := r.ofType.isSome || !r.parents.isEmpty ||
  r.properties.partition.isSome || !r.properties.sequences.isEmpty ||
  !r.properties.constraints.isEmpty || r.properties.attributes.any (fun a => a.identity.isSome || !a.generated.isEmpty)

/-- Existing mutation rules assume ordinary writable targets. A registered
identity, generated field, partition or nonordinary key needs a stronger rule. -/
def blocksPlainContract (s : State) (cmd : Advanced.Statement) : Bool :=
  let target := fun (ns : Option Name) (n : Name) => s.stored.any fun r =>
    r.id.2 == n && ns.all (· == r.id.1) && specialWrite r
  let body := fun b => match b with
    | WithBody.insert c => target c.schema c.table | .update c => target c.schema c.table
    | .delete c => target c.schema c.table | .query _ => false
  let ctes := fun (w : WithStatement) => body w.body || w.bindings.any (fun b => body b.body)
  match cmd with
  | .insert c => target c.schema c.table | .update c => target c.schema c.table
  | .delete c => target c.schema c.table | .merge c => target c.schema c.table
  | .withStatement w => ctes w
  | .explainCommand _ child => match child with
    | .insert c => target c.schema c.table | .update c => target c.schema c.table
    | .delete c => target c.schema c.table | .merge c => target c.schema c.table
    | .withStatement w => ctes w | _ => false
  | .copyCommand c => match c.subject with
    | .relation r _ => c.fromInput && target r.schema r.name
    | .statement b => body b | .merge m => target m.schema m.table | _ => false
  | .alterTable .. | .dropTable .. => true
  | _ => false

def plainDiagnostic := unsupported "ddl.storage_sensitive_target"
  "A mutation or dependent DDL transition for this storage snapshot needs table-specific rules"

end SQLean.DDLContract.TableStorage
