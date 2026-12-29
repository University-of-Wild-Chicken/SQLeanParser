import SQLean.CatalogObjectContract.Lookup
import SQLean.ConversionContract.Json

/-! A conversion inventory already enumerates languages and all pairs of
registered endpoint types. Existing rows can lack OIDs. This is enough to
reject an unauthorized write but cannot identify a writable description. -/
namespace SQLean.CatalogObjectContract.Conversion
open Advanced
open ConversionContract (TypeEntry CastRow Transform Language resolveType languageEntry castEntry transformEntry)
abbrev Inventory := ConversionContract.State

structure Candidate where
  catalog : String
  oid : Option Nat
  authorized : Bool

def cast (s : Inventory) (a b : TypeEntry) (c : CastRow) : Candidate :=
  ⟨"pg_cast",c.oid?,s.superuser || a.owned || b.owned⟩

def transform (s : Inventory) (t : TypeEntry) (r : Transform) : Candidate :=
  ⟨"pg_transform",r.oid?,s.superuser || t.owned⟩

/-- A write requires the live endpoint identities, the corresponding
unique conversion row, and its own object identity, not the type OID. -/
inductive Identified (s : Inventory) : ObjectReference → Candidate → Prop where
  | castRow (src : resolveType s a = .ok x) (dst : resolveType s b = .ok y)
      (row : castEntry s x y = some c) : Identified s (.cast a b) (cast s x y c)
  | transformRow (ty : resolveType s t = .ok x) (lang : languageEntry s n = some l)
      (row : transformEntry s x l = some r) : Identified s (.transform t n) (transform s x r)

def lookup (s : Inventory) : ObjectReference → ConversionContract.Lookup Candidate
  | .cast a b => do
    let x ← resolveType s a
    let y ← resolveType s b
    let some c := castEntry s x y | throw (.sql "42704")
    return cast s x y c
  | .transform t n => do
    let x ← resolveType s t
    let some l := languageEntry s n | throw (.sql "42704")
    let some r := transformEntry s x l | throw (.sql "42704")
    return transform s x r
  | _ => throw .outside

theorem identified_iff : Identified s t c ↔ lookup s t = .ok c := by
  constructor
  · intro h
    cases h with
    | castRow a b r => simp [lookup,a,b,r,bind,Except.bind]; rfl
    | transformRow a b r => simp [lookup,a,b,r,bind,Except.bind]; rfl
  · intro h
    cases t <;> try contradiction
    case cast a b =>
      cases x : resolveType s a <;> simp [lookup,x,bind,Except.bind] at h
      cases y : resolveType s b <;> simp [y] at h
      rename_i u v
      cases z : castEntry s u v <;> simp [z] at h
      cases h
      exact .castRow x y z
    case transform a n =>
      cases x : resolveType s a <;> simp [lookup,x,bind,Except.bind] at h
      cases y : languageEntry s n <;> simp [y] at h
      rename_i u l
      cases z : transformEntry s u l <;> simp [z] at h
      cases h
      exact .transformRow x y z

structure Write (s : Inventory) (t : ObjectReference) (v : Option String) where
  candidate : Candidate
  identified : Identified s t candidate
  authorized : candidate.authorized = true
  oid : Nat
  exactOid : candidate.oid = some oid
  positive : 0 < oid
  text : v.all (fun value => !value.contains (Char.ofNat 0)) = true

def Write.address (w : Write s t v) : Address := ⟨w.candidate.catalog,w.oid,0⟩

inductive Judgment (s : Inventory) (t : ObjectReference) (v : Option String) : Lookup.Decision → Prop where
  | accepted (w : Write s t v) : Judgment s t v (.comment w.address v)
  | missing (miss : lookup s t = .error (.sql code)) : Judgment s t v (.refused code)
  | denied (found : Identified s t c) (denied : c.authorized = false) : Judgment s t v (.refused "42501")

theorem Judgment.excludes (j : Judgment s t v (.refused code)) : ¬ Nonempty (Write s t v) := by
  rintro ⟨w⟩
  have valid := identified_iff.mp w.identified
  cases j with
  | missing miss => rw [miss] at valid; contradiction
  | denied found denied =>
    rw [identified_iff.mp found] at valid
    rw [Except.ok.inj valid,w.authorized] at denied
    contradiction

theorem Judgment.stores (j : Judgment s t v (.comment addr text)) (db : State) (ok : legal db = true) :
    (∃ w : Write s t v, addr = w.address ∧ text = v) ∧
    legal {db with descriptions := (storeComment db addr text).descriptions} = true := by
  cases j with
  | accepted w => exact ⟨⟨w,rfl,rfl⟩,Lookup.legal_comment db _ _ ok w.positive w.text⟩

def inventory? (source : String) : Option Inventory := do
  guard (Lookup.single source "conversionState")
  let some s ← (ConversionContract.decode source).toOption | none
  guard (ConversionContract.legal s)
  return s

structure Checked (source : String) (cmd : CatalogObjectCommand) where
  facts : Inventory
  supplied : inventory? source = some facts
  target : ObjectReference
  value : Option String
  parsed : cmd = .comment target value
  result : Lookup.Decision
  proof : Judgment facts target value result

def inspect? (source : String) : (cmd : CatalogObjectCommand) → Option (Checked source cmd)
  | .extensionMember .. => none
  | .comment t v => do
    let ⟨s,h⟩ ← (inventory? source).attach
    match found : lookup s t with
    | .error (.sql _) => return ⟨s,h,t,v,rfl,_,.missing found⟩
    | .error .outside => none
    | .ok c =>
      if auth : c.authorized then
        let ⟨id,eq⟩ ← c.oid.attach
        if pos : 0 < id then
          if text : v.all (fun str => !str.contains (Char.ofNat 0)) then
            let w : Write s t v := ⟨c,identified_iff.mpr found,auth,id,eq,pos,text⟩
            return ⟨s,h,t,v,rfl,_,.accepted w⟩
        none
      else return ⟨s,h,t,v,rfl,_,.denied (identified_iff.mpr found) (by simpa using auth)⟩

def conditions := [
  "Stable conversion inventory including effective type ownership, the registered type names, all languages and all cast and transform pairs over those types.",
  "A description change affects only the resolved conversion address. Writing it requires the conversion row's own OID."]

end SQLean.CatalogObjectContract.Conversion
