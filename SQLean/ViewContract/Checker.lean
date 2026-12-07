import SQLean.ViewContract.Rejection
import SQLean.SelectContract.Checker

namespace SQLean.ViewContract
open Advanced SelectContract

private def requireProof (p : Prop) [Decidable p] (fail : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error fail

private def certifyName (schema : Option Name) (name : Name) :=
  requireProof (ordinaryName (target schema name) = true)
    (unsupported "view_namespace" "View target requires an ordinary user namespace and representable identifiers")

private def checkCommand (profile : Profile) (tables : Advanced.Catalog) (views : ViewContract.Catalog)
    (inv : inventoryValid tables views = true) (env : EnvironmentEvidence profile (queryCatalog tables) [])
    (fuel : Nat) : (cmd : ViewStatement) → Except Failure (Certificate profile tables views cmd)
  | .define _ => throw (unsupported "view_definition" "Configured views use the view definition catalog")
  | .create schema name aliases q => do
    let ⟨user⟩ ← certifyName schema name
    let ⟨free⟩ ← requireProof (baseObject tables (target schema name) = false ∧ views.contains (target schema name) = false)
      (invalid "view_exists" "The target view name is already occupied")
    let query ← (checkQuery profile (queryCatalog tables) [] q fuel).mapError fun err =>
      match err with
      | .invalid d => if d.code == "relation_binding" && !views.isEmpty then
          unsupported "view_source" "View definitions referencing existing views require their row descriptors"
        else err
      | _ => err
    let ⟨cols⟩ ← requireProof (ColumnsValid aliases query.output)
      (invalid "view_columns" "View columns require sufficient query columns, unique names, determinate collations and at most 1600 attributes")
    return ⟨_, _, inv, env.wellFormed, env.collations, env.supported, .create user free query.valid cols⟩
  | .drop schema name ifExists _ => do
    let ⟨user⟩ ← certifyName schema name
    let ⟨regular⟩ ← requireProof (baseObject tables (target schema name) = false)
      (invalid "view_kind" "DROP VIEW target is a base table or key index")
    let ⟨existing⟩ ← requireProof (views.contains (target schema name) = true ∨ ifExists = true)
      (invalid "view_missing" "View does not exist in the supplied inventory")
    return ⟨_, _, inv, env.wellFormed, env.collations, env.supported, .drop user regular existing⟩

def check (profile : Profile) (tables : Advanced.Catalog) (views : ViewContract.Catalog)
    (cmd : ViewStatement) (fuel : Nat := 1024) (namespaceState : Option TableNamespace.State := none) : Except Failure (Certificate profile tables views cmd) := do
  if fuel = 0 then throw exhausted
  if let some (code,_) := reject? namespaceState cmd then
    throw (invalid code (if code == "view_parameter" then "A stored view cannot bind an external query parameter"
      else "The view name is absent from every searched namespace"))
  let ⟨inv⟩ ← requireProof (inventoryValid tables views = true) (unsupported "view_inventory"
    "The profile requires distinct regular views, public search-path visibility and known key-index names in user namespaces")
  let ⟨env⟩ ← checkEnvironment profile (queryCatalog tables) []
  checkCommand profile tables views inv env fuel cmd

end SQLean.ViewContract
