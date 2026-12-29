import SQLean.LibraryLoadContract.Json

namespace SQLean.LibraryLoadContract.Prerequisites
open Lean (Json toJson)

def compact (source : String) : Bool := Id.run do
  let .ok obj := Json.parse source >>= Json.getObj? | return false
  return (obj.get? "tables").any (·.getArr?.isOk) &&
    obj.toList.all (fun (k,v) => k == "tables" || (k == "rawModeVariables" && v == Json.arr #[]))

theorem loaded {session filename} (c : Certificate session filename) :
    c.library.identity ∈ c.after.loaded := by
  rw [c.transition]
  unfold result
  split
  · rename_i h
    simpa using h
  · simp

theorem alreadyLoaded {session filename} (c : Certificate session filename)
    (h : c.library.identity ∈ c.before.loaded) : c.after = c.before := by
  rw [c.transition]
  simp [result,h]

theorem alias {session first second} (one : Certificate session first)
    (two : Certificate (some one.after) second) (same : two.library.identity = one.library.identity) :
    two.after = one.after := by
  have before := Option.some.inj two.supplied
  refine (alreadyLoaded two ?_).trans before.symm
  rw [same,← before]
  exact loaded one

theorem denied {s filename} (blocked : allowed s filename = false) :
    ¬ Nonempty (Certificate (some s) filename) := by
  rintro ⟨c⟩
  have permitted := c.permission
  rw [← Option.some.inj c.supplied,blocked] at permitted
  contradiction

def report (filename : String) : Json :=
  Json.mkObj [("kind","library-load-prerequisites"),("filename",toJson filename),
    ("searchPath",toJson (!filename.contains '/')),("macroValid",toJson (validMacro filename)),
    ("obligations",toJson ["libraryLoadState","effective-role","backend-path-resolution",
      "file-identity","already-loaded-or-initializable"]),
    ("conditions",toJson [
      "One POSIX PostgreSQL backend with stable path expansion, platform suffix, file identities and ABI compatibility.",
      "Initialization is a caller observation. Loaded identities survive transaction rollback. Module-specific effects are external."])]

end SQLean.LibraryLoadContract.Prerequisites
