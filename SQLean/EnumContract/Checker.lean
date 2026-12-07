import SQLean.EnumContract.Spec
import SQLean.NominalContract.Checker

namespace SQLean.EnumContract
open Advanced NominalContract SelectContract

private def checkLocalEdit (s : Snapshot) : (cmd : EnumDDL) → Except Failure {after // Transition s cmd after}
  | ⟨schema,name,.create labels,none⟩ => do
    match h : destination s schema name with
    | none => throw (unsupported "enum_creation_schema" "Unqualified CREATE TYPE needs the effective creation schema")
    | some id =>
      if space : simpleCreate s id then
        if valid : labels.all labelOK then
          if unique : labels.Nodup then return ⟨_, .create h space valid unique⟩
          else throw (invalid "enum_duplicate_label" "Duplicate enum label")
        else throw (invalid "enum_label_length" "Enum labels must fit in 63 UTF-8 bytes without NUL")
      else if s.enums.any (·.id == id) then throw (invalid "enum_duplicate_type" "An enum with this name already exists")
      else throw (unsupported "enum_namespace" "CREATE requires a closed user namespace and two free, untruncated type names")
  | ⟨schema,name,.add new conditional placement,none⟩ => do
    match h : lookupBase s schema name with
    | some (.enumeration e) =>
      if present : new ∈ e.labels then
        if cond : conditional = true then return ⟨s, cond ▸ .already h present⟩
        else throw (invalid "enum_duplicate_label" "The enum label already exists")
      else if valid : labelOK new then
        match pos : insertLabel e.labels new placement with
        | some _ => return ⟨_, .add h present valid pos⟩
        | none => throw (invalid "enum_neighbor" "The neighboring enum label does not exist")
      else throw (invalid "enum_label_length" "Enum labels must fit in 63 UTF-8 bytes without NUL")
    | _ => throw (unsupported "enum_binding" "The target must resolve to a registered enum")
  | ⟨schema,name,.rename old new,none⟩ => do
    match h : lookupBase s schema name with
    | some (.enumeration e) =>
      if oldLabel : old ∈ e.labels then
        if duplicate : new ∈ e.labels then throw (invalid "enum_duplicate_label" "The new label already exists")
        else if valid : labelOK new then return ⟨_, .rename h oldLabel duplicate valid⟩
        else throw (invalid "enum_label_length" "Enum labels must fit in 63 UTF-8 bytes without NUL")
      else throw (invalid "enum_old_label" "The old enum label does not exist")
    | _ => throw (unsupported "enum_binding" "The target must resolve to a registered enum")
  | ⟨_,_,_,some _⟩ => throw (unsupported "enum_database" "Expected an unqualified database reference")

private def checkEdit (s : Snapshot) (cmd : EnumDDL) : Except Failure {out // Transition s cmd out} := do
  match present : cmd.database with
  | none => checkLocalEdit s cmd
  | some db =>
    if s.database.isNone then throw (unsupported "enum_database" "Supply typeCatalog.database to resolve a three-part name")
    if same : s.database = some db then
      if schema : cmd.schema.isSome then
        let result ← checkLocalEdit s {cmd with database := none}
        return ⟨_,.qualified present same schema result.property⟩
      throw (invalid "enum_database" "A database qualifier requires a schema")
    throw (invalid "postgresql.0A000" "Cross-database references are not implemented")

def check (input : Option Snapshot) (command : EnumDDL) (fuel : Nat := 1024) :
    Except Failure (Certificate input command) := do
  if fuel == 0 then throw exhausted
  match declared : input with
  | none => throw (unsupported "type_catalog_missing" "Enum DDL requires a type catalog")
  | some s =>
    if wf : WellFormed s then
      let after ← checkEdit s command
      if resulting : WellFormed after.val then return ⟨s,declared,after.val,wf,resulting,after.property⟩
      else throw (invalid "enum_catalog" "Invalid successor catalog")
    else throw (invalid "enum_catalog" "Invalid input type catalog")

private def identityJson (id : Identity) := Lean.Json.mkObj [("schema", Lean.toJson id.schema), ("name", Lean.toJson id.name)]

private def existingRow (rows : Array Lean.Json) (id : Identity) : Lean.Json :=
  (rows.find? (fun j =>
    (j.getObjVal? "schema" >>= (·.getStr?)).toOption == some id.schema &&
    (j.getObjVal? "name" >>= (·.getStr?)).toOption == some id.name)).getD (identityJson id)

def outputJson (schema : Lean.Json) (s : Snapshot) : Lean.Json := Id.run do
  let types := (schema.getObjVal? "typeCatalog").toOption.getD (Lean.Json.mkObj [])
  let oldEnums := (types.getObjVal? "enums" >>= (·.getArr?)).toOption.getD #[]
  let enums := s.enums.map (fun e => (existingRow oldEnums e.id).setObjVal! "labels" (Lean.toJson e.labels))
  let oldOtherTypes := (types.getObjVal? "otherTypes" >>= (·.getArr?)).toOption
  let mut updated := types.setObjVal! "enums" (Lean.toJson enums)
  if oldOtherTypes.isSome || !s.otherTypes.isEmpty then
    updated := updated.setObjVal! "otherTypes" (Lean.toJson (s.otherTypes.map (existingRow (oldOtherTypes.getD #[]))))
  return schema.setObjVal! "typeCatalog" updated

def reportConditions := ["Catalog changes describe successful autocommit completion. Ownership, CREATE privilege, locks and concurrent DDL are external.",
  "The effective creation schema and closed type namespaces must reflect PostgreSQL, including composite, array, domain and extension type names."]

end SQLean.EnumContract
