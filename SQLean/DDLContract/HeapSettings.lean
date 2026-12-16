import SQLean.SyntaxBase

namespace SQLean.DDLContract.TableStorage

/-- PostgreSQL 16 heap parallel_workers accepts 0 through 1024.
Only canonical unsigned decimal inputs are handled here. Other numeric
grammars and failures remain available to the full reloptions checker. -/
def parallelWorkers (value : String) : Bool :=
  value.length ≤ 4 && value.toNat?.any (fun n => n ≤ 1024 && toString n == value)

theorem parallelWorkers_bound (s : String) (h : parallelWorkers s = true) :
    ∃ n : Nat, s.toNat? = some n ∧ n ≤ 1024 ∧ toString n = s := by
  unfold parallelWorkers at h
  cases h' : s.toNat? with
  | none => simp [h'] at h
  | some n =>
    simp [h'] at h
    exact ⟨n,rfl,h.2⟩

def heapSettings (entries : List (Name × Option Name)) : Option (List String) := do
  guard (entries.map Prod.fst).Nodup
  let mut opts := []
  for (k,v) in entries do
    let value ← v
    match k with
    | "oids" => guard (value == "false")
    | "parallel_workers" => guard (parallelWorkers value)
    | "fillfactor" => let n ← value.toNat?; guard (10 ≤ n && n ≤ 100)
    | "autovacuum_enabled" | "user_catalog_table" => guard (["true","false","on","off"].contains value)
    | _ => none
    unless k == "oids" do opts := opts ++ [k ++ "=" ++ value]
  return opts

end SQLean.DDLContract.TableStorage
