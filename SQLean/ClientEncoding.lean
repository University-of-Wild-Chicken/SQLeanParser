import SQLean.PostgresEncoding

/-! The 16.15 client_encoding check hook under the stock UTF8 database
profile. The server clips a GUC_IS_NAME string by byte count, then resolves
its encoding alias. The persistent setting retains the *original* literal. -/
namespace SQLean.ClientEncoding
open PostgresEncoding

def condition := "Client encoding checks assume a UTF8 database, PostgreSQL 16.15 built-in default conversions in both directions, no added or shadowing conversions and no extra hooks."

def conversion (source target : Nat) : Bool :=
  builtinConversions.any fun (_,a,b) => a == source && b == target

/-- SQL_ASCII (0) and UTF8 (6) need no transcoding. A conversion in one
direction alone is insufficient for a successful negotiation. -/
def usable (id : Nat) : Bool :=
  id == 0 || id == 6 || (conversion id 6 && conversion 6 id)

def check (raw : String) : Except String String :=
  match resolve (clipName raw) with
  | none => .error "22023"
  | some (id,display) => if usable id then .ok display else .error "0A000"

def Converts (a b : Nat) : Prop := ∃ oid, (oid,a,b) ∈ builtinConversions

theorem conversion_iff : conversion a b = true ↔ Converts a b := by
  simp only [conversion,List.any_eq_true,Converts]
  constructor
  · rintro ⟨⟨oid,x,y⟩,mem,test⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    exact ⟨oid,test.1 ▸ test.2 ▸ mem⟩
  · rintro ⟨oid,mem⟩
    exact ⟨(oid,a,b),mem,by simp⟩

theorem check_iff : check raw = .ok name ↔
    ∃ i, resolve (clipName raw) = some (i,name) ∧
      (i = 0 ∨ i = 6 ∨ (Converts i 6 ∧ Converts 6 i)) := by
  have iff (id : Nat) : usable id = true ↔
      id = 0 ∨ id = 6 ∨ (Converts id 6 ∧ Converts 6 id) := by
    simp [usable,conversion_iff,or_assoc]
  cases h : resolve (clipName raw) with
  | none => simp [check,h]
  | some p =>
    obtain ⟨i,v⟩ := p
    cases hu : usable i <;> simp [check,h,← iff,and_assoc,hu]

theorem unknown_iff : check raw = .error "22023" ↔ resolve (clipName raw) = none := by
  unfold check
  split
  · simp_all
  · split <;> simp_all

theorem unavailable_iff : check raw = .error "0A000" ↔
    ∃ i name, resolve (clipName raw) = some (i,name) ∧ usable i = false := by
  cases h : resolve (clipName raw) with
  | none => simp [check,h]
  | some p =>
    obtain ⟨i,v⟩ := p
    cases hu : usable i <;> simp [check,h,hu]

end SQLean.ClientEncoding
