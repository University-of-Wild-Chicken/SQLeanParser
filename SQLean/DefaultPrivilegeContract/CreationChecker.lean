import SQLean.DefaultPrivilegeContract.CreationSpec
import SQLean.DefaultPrivilegeContract.Checker
import SQLean.SequenceContract.Checker

namespace SQLean.DefaultPrivilegeContract
open Advanced SelectContract SequenceContract
private def mismatch := unsupported "sequence.acl_catalog" "The ACL, role, sequence and template snapshots must describe the same session and objects"
private def fact (p : Prop) [Decidable p] : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error mismatch

private def install (tables : Advanced.Catalog) (sc : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (types : Option NominalContract.Snapshot) (seqs : Option Inventory) (r : Registry) (acl : PrivilegeContract.State)
    (cmd : SequenceDDL) (fuel : Nat) : Except Failure (CreationCertificate tables sc roles types seqs r acl cmd) := do
  let plan := do return ← creationGrantPlan r (← types) (← seqs) cmd
  let cert ← SequenceContract.check tables sc roles types seqs cmd fuel plan
  have derived : plan = creationGrantPlan r cert.before.types cert.before.sequences cmd := by
    simp [plan,cert.typesSupplied,cert.sequencesSupplied]
  let ⟨templates⟩ ← fact (legal cert.before.roles r = true)
  let ⟨clear⟩ ← fact (coherent r cert.before.roles.schema cert.before.sequences = true)
  let ⟨aclOK⟩ ← fact (reachableAcl r cert.before acl = true)
  if added : newRelation cert.before cert.output = true then
    match pdef : plan with
    | none => throw mismatch
    | some p =>
      let ⟨ns⟩ ← fact (acl.namespaces.contains p.target.schema = true)
      let ⟨fresh⟩ ← fact (acl.objects.any (fun o => (o.id.kind == .table || o.id.kind == .sequence) &&
        o.id.schema == some p.target.schema && o.id.name == p.target.name) = false)
      let out := insertSequenceAcl acl r p
      let registry := withExternalGrantees r p
      let ⟨oa⟩ ← fact (reachableAcl registry cert.output out = true)
      let ⟨ot⟩ ← fact (legal cert.output.roles registry = true)
      let ⟨os⟩ ← fact (coherent registry cert.output.roles.schema cert.output.sequences = true)
      return ⟨plan,cert,derived,templates,clear,aclOK,out,registry,.inr ⟨p,pdef,added,ns,fresh,rfl,rfl⟩,oa,ot,os⟩
  else
    let ⟨oa⟩ ← fact (reachableAcl r cert.output acl = true)
    let ⟨ot⟩ ← fact (legal cert.output.roles r = true)
    let ⟨os⟩ ← fact (coherent r cert.output.roles.schema cert.output.sequences = true)
    return ⟨plan,cert,derived,templates,clear,aclOK,acl,r,.inl ⟨Bool.eq_false_iff.mpr added,rfl,rfl⟩,oa,ot,os⟩

inductive SequenceEvidence (tables : Advanced.Catalog) (sc : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (types : Option NominalContract.Snapshot) (seqs : Option Inventory) (defaults : Option Registry)
    (acls : Option PrivilegeContract.State) (cmd : SequenceDDL) where
  | ordinary (cert : SequenceContract.Certificate tables sc roles types seqs cmd) (plain : defaults = none)
      (frame : acls = none ∨ newRelation cert.before cert.output = false)
  | templates (cert : SequenceContract.Certificate tables sc roles types seqs cmd) (data : defaults = some r)
      (objects : acls = none) (linked : SequenceLink r cert.before cert.output)
  | installed (cert : CreationCertificate tables sc roles types seqs r acl cmd) (data : defaults = some r)
      (objects : acls = some acl)

def checkSequence (tables : Advanced.Catalog) (sc : Option SchemaContract.Context) (roles : Option RoleContract.Catalog)
    (types : Option NominalContract.Snapshot) (seqs : Option Inventory) (defaults : Option Registry)
    (acls : Option PrivilegeContract.State) (cmd : SequenceDDL) (fuel : Nat) :
    Except Failure (SequenceEvidence tables sc roles types seqs defaults acls cmd) := do
  match hr : defaults, ha : acls with
  | some r,some acl => return .installed (← install tables sc roles types seqs r acl cmd fuel) hr ha
  | some r,none =>
    let cert ← SequenceContract.check tables sc roles types seqs cmd fuel
    let link ← checkSequenceLink r cert.before cert.output
    return .templates cert hr ha link.down
  | none,_ =>
    let cert ← SequenceContract.check tables sc roles types seqs cmd fuel
    if h : acls = none ∨ newRelation cert.before cert.output = false then return .ordinary cert hr h
    throw (unsupported "sequence.catalog_projection" "Sequence creation with an object ACL registry requires default privilege templates")

def SequenceEvidence.before : SequenceEvidence tabs sc roles types seqs defs acls cmd → SequenceContract.State
  | .ordinary c .. | .templates c .. => c.before | .installed c .. => c.sequence.before

def SequenceEvidence.output : SequenceEvidence tabs sc roles types seqs defs acls cmd → SequenceContract.State
  | .ordinary c .. | .templates c .. => c.output | .installed c .. => c.sequence.output

def SequenceEvidence.outputTemplates : SequenceEvidence tabs sc roles types seqs defs acls cmd → Option Registry
  | .ordinary .. => none | .templates (r := r) c .. => some (afterSequence r c.before c.output)
  | .installed c .. => some c.afterRegistry

def SequenceEvidence.installedAcl : SequenceEvidence tabs sc roles types seqs defs acls cmd → Option PrivilegeContract.State
  | .installed c .. => some c.afterAcl | _ => none
end SQLean.DefaultPrivilegeContract
