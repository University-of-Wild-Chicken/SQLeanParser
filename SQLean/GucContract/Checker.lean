import SQLean.GucContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.GucContract
open Advanced SelectContract

def key (n : String) : Except Failure {k // Names n k} := do
  if h : Names n .seqscan then return ⟨_,h⟩
  if h : Names n .indexscan then return ⟨_,h⟩
  if h : Names n .hashjoin then return ⟨_,h⟩
  throw (unsupported "guc_name" "The setting is outside the registered Boolean USERSET settings")

private def value (reset : Bool) : (v : Option String) → Except Failure {b // Value reset v b}
  | none => .ok ⟨_,.defaultValue⟩
  | some s => do
    if h : accepts s true then return ⟨_,.literal h⟩
    if h : accepts s false then return ⟨_,.literal h⟩
    throw (invalid "postgresql.22023" "Invalid value for a Boolean configuration parameter")

def check (s : State) (cmd : GucCommand) (fuel : Nat := 1024) : Except Failure (Certificate s cmd) := do
  if fuel = 0 then throw exhausted
  if let some code := actionError cmd then throw (invalid ("postgresql." ++ code) "PostgreSQL rejects this SET parse action")
  if a : s.autocommit then
    match eq : cmd with
    | .show n =>
      let k ← key n
      return ⟨_,_,_,eq.symm ▸ Transition.showValue a k.property⟩
    | .reset n =>
      let k ← key n
      return ⟨_,_,_,eq.symm ▸ Transition.reset a k.property⟩
    | .set mode n input =>
      let k ← key n
      let b ← value (s.reset.get k.val) input
      if localMode : mode = .localScope then
        return ⟨_,_,_,eq.symm ▸ localMode ▸ Transition.localScope a k.property b.property⟩
      else return ⟨_,_,_,eq.symm ▸ Transition.set a localMode k.property b.property⟩
    | .assign .. | .readPath .. | .special .. =>
      throw (unsupported "guc_catalog" "This command requires a session settings catalog")
    | .resetAll | .showAll =>
      throw (unsupported "guc_all" "ALL requires the complete PostgreSQL settings catalog")
  else throw (unsupported "guc_transaction" "This GUC profile requires standalone autocommit statements")

end SQLean.GucContract
