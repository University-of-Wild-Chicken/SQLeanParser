import SQLean.ExtensionContract.Spec

/-! Names in pg_namespace.nspacl::text[] use ACL identifier quoting,
not SQL string quoting. An empty grantee denotes PUBLIC. Absence of a
pg_namespace ACL row denotes the owner's default privileges, whereas an
explicit ACL may revoke CREATE from the owner. -/
namespace SQLean.ExtensionContract.NamespaceAcl

structure Entry where
  grantee : Option Name
  grantor : Name
  usage : Bool
  create : Bool
  deriving BEq, Repr

private def quoted (acc : List Char) : List Char → Option (Name × List Char)
  | '"' :: '"' :: cs => quoted ('"' :: acc) cs
  | '"' :: cs => some (String.ofList acc.reverse,cs)
  | c :: cs => quoted (c :: acc) cs
  | [] => none

private def role (xs : List Char) : Option (Name × List Char) := do
  let (n,rest) ← match xs with
    | '"' :: cs => quoted [] cs
    | _ =>
      let ordinary := fun (c : Char) => c.isAlphanum || c == '_'
      pure (String.ofList (xs.takeWhile ordinary),xs.dropWhile ordinary)
  guard (idOk n)
  return (n,rest)

/-- Grant options do not confer additional schema privileges. Accept
the PostgreSQL 16 schema mask order, ignoring only the option flags. -/
def entry? (text : String) : Option Entry := do
  let (grantee,tail) ← match text.toList with
    | '=' :: cs => pure (none,cs)
    | xs => do
      let (who,'=' :: cs) ← role xs | none
      pure (some who,cs)
  let mask := String.ofList (tail.takeWhile (· != '/'))
  let '/' :: xs := tail.dropWhile (· != '/') | none
  let (grantor,[]) ← role xs | none
  guard (["U","C","U*","C*","UC","U*C","UC*","U*C*"].contains mask)
  guard (grantee.isSome || !mask.contains '*')
  return ⟨grantee,grantor,mask.contains 'U',mask.contains 'C'⟩

def permits (s : State) (entries : List Entry) : Bool :=
  entries.any (fun e => e.create && e.grantee.all (owns s))

/-- CREATE is determined by an applicable grant, independently of
grantor, grant option, and USAGE on this or any other schema. -/
theorem permits_iff : permits s entries = true ↔
    ∃ e ∈ entries, e.create = true ∧ ∀ name, e.grantee = some name →
      s.superuser = true ∨ s.actor = name ∨ name ∈ s.ownedRoles := by
  simp [permits,owns,Option.all]
  apply exists_congr
  intro e
  cases e.grantee <;> simp [or_assoc]

def fromMember (s : State) (m : Member) : Option Bool := do
  guard (m.object.catalog == .pgNamespace)
  match m.acl with
  | [] => return owns s (← m.object.owner)
  | [acl] =>
    guard (acl.subId == 0)
    return permits s (← acl.items.mapM entry?)
  | _ => none

def create? (s : State) (dst : Name) : Option Bool := do
  if s.superuser then return true
  let m ← s.objects.find? (fun x => x.object.catalog == .pgNamespace && x.object.name == dst)
  fromMember s m

end SQLean.ExtensionContract.NamespaceAcl
