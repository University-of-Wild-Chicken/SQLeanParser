import SQLean.LibraryLoadContract.Spec
import SQLean.SelectContract.Checker

namespace SQLean.LibraryLoadContract
open SelectContract

private def need (p : Prop) [Decidable p] (err : Failure) : Except Failure (PLift p) :=
  if h : p then pure ⟨h⟩ else throw err

def check (state : Option State) (filename : String) (fuel : Nat) : Except Failure (Certificate state filename) := do
  if fuel == 0 then throw exhausted
  match h : state with
  | none => throw (unsupported "load.session" "Supply a backend library and file-resolution snapshot")
  | some s =>
    let ⟨wf⟩ ← need (legal s = true) (invalid "load.session" "Inconsistent loader inventory")
    let ⟨auth⟩ ← need (allowed s filename = true) (invalid "postgresql.42501" "Restricted LOAD requires a file directly in the plugins directory")
    unless validMacro filename do throw (invalid "postgresql.42602" "Unrecognized dynamic library path macro")
    match hit : s.libraries.find? (fun l => l.spellings.contains filename) with
    | none =>
      if s.absent.contains filename then throw (invalid "postgresql.58P01" "The library file is absent from the observed path")
      throw (unsupported "load.resolution" "No resolution observation for this library spelling")
    | some lib =>
      let ⟨ready⟩ ← need (lib.identity ∈ s.loaded ∨ lib.loadable = true) (unsupported "load.initialization" "Library compatibility or initialization is unverified")
      let ⟨out⟩ ← need (legal (result s lib.identity) = true) (invalid "load.output" "Inconsistent loader successor")
      return ⟨s,h,wf,auth,lib,hit,ready,_,rfl,out⟩

end SQLean.LibraryLoadContract
