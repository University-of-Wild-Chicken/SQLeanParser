import SQLean.DefaultPrivilegeContract.Spec
namespace SQLean.DefaultPrivilegeContract
open Advanced SequenceContract

/-- PostgreSQL replaces the global default with an explicit global template,
then unions the schema template with it, including each grant option. -/
def sequenceRights (r : Registry) (owner schema : Name) : List Right :=
  let globalKey : Key := ⟨owner,none,.sequences⟩
  let localKey : Key := ⟨owner,some schema,.sequences⟩
  let base := ((r.rows.find? (·.key == globalKey)).map (·.acl)).getD (baseline globalKey)
  let localAcl := ((r.rows.find? (·.key == localKey)).map (·.acl)).getD []
  localAcl.foldl (fun acl a => applyRight (.grant a.grantable) acl a.grantee a.privilege) base

def creationGrantPlan (r : Registry) (types : NominalContract.Snapshot) (snapshot : Inventory) (cmd : SequenceDDL) : Option CreationGrants := do
  guard cmd.create
  let actor := snapshot.actor
  let ns ← if cmd.persistence == .temporary then snapshot.tempNamespace
    else cmd.target.schema.orElse (fun _ => types.creationSchema)
  return ⟨⟨ns,cmd.target.name⟩,actor,((sequenceRights r actor ns).filterMap (·.grantee)).eraseDups⟩

def reachableAcl (r : Registry) (s : SequenceContract.State) (acl : PrivilegeContract.State) :=
  PrivilegeContract.wellFormed acl && acl.database == r.database && acl.currentUser == s.roles.schema.currentUser &&
    acl.sessionUser == s.roles.schema.sessionUser && sameSet acl.roles s.roles.schema.roles

def insertSequenceAcl (acl : PrivilegeContract.State) (r : Registry) (plan : CreationGrants) : PrivilegeContract.State :=
  let id : PrivilegeContract.ObjectId := ⟨.sequence,plan.target.name,some plan.target.schema⟩
  let entries := (sequenceRights r plan.owner plan.target.schema).map (fun a =>
    PrivilegeContract.Entry.mk id none a.privilege a.grantee plan.owner a.grantable)
  {acl with objects := acl.objects ++ [PrivilegeContract.Object.mk id plan.owner []], acl := acl.acl ++ entries}

def withExternalGrantees (r : Registry) (plan : CreationGrants) :=
  {r with externalObjectClear := r.externalObjectClear.filter (fun n => n != plan.owner && !plan.grantees.contains n)}

def newRelation (before after : SequenceContract.State) := before.types.relations != after.types.relations

/-- In the complete branch the grantee plan used for role dependencies is
derived from the same templates as the installed object ACL. -/
structure CreationCertificate (tables : Advanced.Catalog) (schemas : Option SchemaContract.Context)
    (roles : Option RoleContract.Catalog) (types : Option NominalContract.Snapshot) (seqs : Option Inventory)
    (r : Registry) (acl : PrivilegeContract.State) (cmd : SequenceDDL) where
  plan : Option CreationGrants
  sequence : SequenceContract.Certificate tables schemas roles types seqs cmd plan
  derived : plan = creationGrantPlan r sequence.before.types sequence.before.sequences cmd
  templates : legal sequence.before.roles r = true
  clearance : coherent r sequence.before.roles.schema sequence.before.sequences = true
  aclInput : reachableAcl r sequence.before acl = true
  afterAcl : PrivilegeContract.State
  afterRegistry : Registry
  install : (newRelation sequence.before sequence.output = false ∧ afterAcl = acl ∧ afterRegistry = r) ∨
    ∃ p, plan = some p ∧ newRelation sequence.before sequence.output = true ∧
      acl.namespaces.contains p.target.schema = true ∧
      acl.objects.any (fun o => (o.id.kind == .table || o.id.kind == .sequence) &&
        o.id.schema == some p.target.schema && o.id.name == p.target.name) = false ∧
      afterAcl = insertSequenceAcl acl r p ∧ afterRegistry = withExternalGrantees r p
  aclOutput : reachableAcl afterRegistry sequence.output afterAcl = true
  templatesOutput : legal sequence.output.roles afterRegistry = true
  sequenceOutput : coherent afterRegistry sequence.output.roles.schema sequence.output.sequences = true
end SQLean.DefaultPrivilegeContract
