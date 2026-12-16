import SQLean.TypeModifierContract.Spec
import SQLean.DDLContract.Checker

namespace SQLean.TypeModifierContract
open Advanced SelectContract

private def failure : Issue → Failure
  | .outside => unsupported "type_modifier_catalog" "The type modifier input function or statement analysis needs additional catalog evidence"
  | .sql state => invalid ("postgresql." ++ state) "PostgreSQL rejected the written type modifier"

def checkCatalog (snap : Option NominalContract.Snapshot) :
    Except Failure (PLift (∀ s ∈ snap, NominalContract.WellFormed s)) := do
  match eq : snap with
  | none => return ⟨by simp [eq]⟩
  | some s =>
    if h : NominalContract.WellFormed s then return ⟨by simpa [eq] using h⟩
    else throw (invalid "type_modifier_catalog" "The supplied type inventory is inconsistent")

def checkQuery (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (q : Advanced.Query) (fuel : Nat) :
    Except Failure (QueryCertificate p c ps snap q) := do
  if fuel == 0 then throw exhausted
  let ⟨h⟩ ← checkCatalog snap
  match eq : query snap q p with
  | .ok normalized => return ⟨normalized,h,eq,← SelectContract.checkQuery p c ps normalized fuel⟩
  | .error e => throw (failure e)

def checkTable (p : Profile) (c : Catalog) (ps : SelectContract.ParameterEnv)
    (snap : Option NominalContract.Snapshot) (t : CreateTable) (fuel : Nat) :
    Except Failure (TableCertificate p c ps snap t) := do
  if fuel == 0 then throw exhausted
  let ⟨h⟩ ← checkCatalog snap
  match eq : table snap c t with
  | .ok normalized => return ⟨normalized,h,eq,← DDLContract.check p c ps (.createTable normalized) fuel⟩
  | .error e => throw (failure e)

end SQLean.TypeModifierContract
