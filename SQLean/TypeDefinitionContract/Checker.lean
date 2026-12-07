import SQLean.TypeDefinitionContract.Spec
import SQLean.SelectContract.ExpressionChecker

namespace SQLean.TypeDefinitionContract
open Advanced SelectContract

private def snapshot := unsupported "type_definition.catalog" "Supply the complete name, type and dependency inventory"
private def denied := invalid "type_definition.privilege" "The effective role lacks the required privilege"
private def nameError := invalid "type_definition.name" "The named object is missing or has a conflicting name"
private def violation := invalid "domain.constraint" "Stored values violate the requested domain constraint"
private def outside := unsupported "type_definition.type" "This type, literal or dependency needs additional rules"
private def need (p : Prop) [Decidable p] (f : Failure) : Except Failure (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error f

private def dataFailure (d : Domain) := if d.values.isNone then snapshot else violation

private def stepDomain (d : Domain) : (a : DomainAlter) → Except Failure {r // DomainStep d a r}
  | .defaultValue none => do return ⟨_,.dropDefault⟩
  | .defaultValue (some v) => do
    match h : defaultFor d.base v with
    | none => throw outside
    | some _ => return ⟨_,.setDefault h⟩
  | .nullability b => do
    let ⟨h⟩ ← need ((!b || d.notNull || d.values.any (·.all Option.isSome)) = true) (dataFailure d)
    return ⟨_,.nullability h⟩
  | .addCheck n p skip => do
    let ⟨name⟩ ← need ((!(d.constraints.map (·.name)).contains n) = true) nameError
    let ⟨bound⟩ ← need (boundedTest p = true) outside
    let ⟨safe⟩ ← need ((skip || d.values.any (·.all (accepts p))) = true) (dataFailure d)
    return ⟨_,.add name bound safe⟩
  | .validate n => do
    match found : d.constraints.find? (·.name == n) with
    | none => throw nameError
    | some c =>
      let ⟨safe⟩ ← need ((c.validated || d.values.any (·.all (accepts c.predicate))) = true) (dataFailure d)
      return ⟨_,.validate found safe⟩
  | .dropCheck n guarded _ => do
    match found : d.constraints.find? (·.name == n) with
    | none =>
      let ⟨g⟩ ← need (guarded = true) nameError
      let ⟨absent⟩ ← need ((!(d.constraints.map (·.name)).contains n) = true) snapshot
      return ⟨_,g ▸ DomainStep.absent absent⟩
    | some c =>
      let ⟨clear⟩ ← need (c.dropClear = true) snapshot
      return ⟨_,.drop found clear⟩

private def checkClauses (d : Domain) : (cs : List DomainClause) → Except Failure {r // Clauses d cs r}
  | [] => .ok ⟨_,.nil⟩
  | .defaultValue v :: tail => do
      let ⟨next,h⟩ ← stepDomain d (.defaultValue (some v))
      let ⟨_,ht⟩ ← checkClauses next tail
      return ⟨_,.defaultValue h ht⟩
  | .nullability b :: tail => do
      let ⟨next,h⟩ ← stepDomain d (.nullability b)
      let ⟨_,ht⟩ ← checkClauses next tail
      return ⟨_,.nullability h ht⟩
  | .check n p :: tail => do
      let ⟨next,h⟩ ← stepDomain d (.addCheck n p false)
      let ⟨_,ht⟩ ← checkClauses next tail
      return ⟨_,.check h ht⟩

private def checkAttribute (s : State) (c : Composite) : (a : CompositeAlter) → Except Failure {slots // AttributeStep s c a slots}
  | .add n t => do
    match ht : buildAttribute s (n,t) with
    | none => throw outside
    | some _ =>
      let ⟨space⟩ ← need (c.slots.length < 1600) (invalid "composite.capacity" "The physical attribute limit is exhausted")
      let ⟨fresh⟩ ← need ((!(c.slots.filterMap id).any (·.name == n)) = true) nameError
      return ⟨_,.add ht space fresh⟩
  | .drop n guarded => do
    if h : (c.slots.filterMap id).any (·.name == n) then return ⟨_,.drop h⟩
    let ⟨g⟩ ← need (guarded = true) nameError
    let ⟨absent⟩ ← need ((!(c.slots.filterMap id).any (·.name == n)) = true) snapshot
    return ⟨_,g ▸ AttributeStep.absent absent⟩
  | .change n t => do
    match ht : buildAttribute s (n,t) with
    | none => throw outside
    | some _ =>
      let ⟨found⟩ ← need ((c.slots.filterMap id).any (·.name == n) = true) nameError
      return ⟨_,.change ht found⟩

private def creation (s : State) (ns : Option Name) (n : Name) (comp : Bool) :
    Except Failure {i // target s ns n = some i ∧ fresh s i comp = true} := do
  match h : target s ns n with
  | none => throw nameError
  | some i =>
    unless s.schemas.contains i.schema do throw nameError
    unless s.createSchemas.contains i.schema do throw denied
    unless s.closedNames.contains n do throw snapshot
    if (s.composites.map (·.id) ++ s.domains.map (·.id) ++ s.bases.map (·.id)).contains i then throw nameError
    let ⟨hf⟩ ← need (fresh s i comp = true) snapshot
    return ⟨i,h,hf⟩

private def resolution (s : State) (ns : Option Name) (n : Name) (resolve : State → Option Name → Name → Option Id) :
    Except Failure {i // n ∈ s.closedNames ∧ resolve s ns n = some i} := do
  let ⟨closed⟩ ← need (n ∈ s.closedNames) snapshot
  if ns.any (fun x => !s.usableSchemas.contains x) then throw denied
  match h : resolve s ns n with
  | none => throw nameError
  | some i => return ⟨i,closed,h⟩

private def run (s : State) : (cmd : TypeDefinition) → Except Failure {r // Transition s cmd r}
  | ⟨ns,n,.createDomain t cs⟩ => do
    let ⟨i,addr,space⟩ ← creation s ns n false
    match ht : fieldType t with
    | none => throw outside
    | some b =>
      let ⟨usage⟩ ← need (s.builtinUsage.contains b.name = true) denied
      let ⟨int⟩ ← need ((rank b).isSome = true) outside
      let ⟨coherent⟩ ← need (consistent cs = true) (invalid "domain.conflict" "Conflicting domain clauses")
      let ⟨_,h⟩ ← checkClauses (newDomain i s.actor b) cs
      return ⟨_,.domain addr space ht usage int coherent h⟩
  | ⟨ns,n,.alterDomain a⟩ => do
    let ⟨i,closed,addr⟩ ← resolution s ns n resolved
    match found : s.domains.find? (·.id == i) with
    | none => throw (if s.otherTypes.contains i then snapshot else nameError)
    | some d =>
      let ⟨own⟩ ← need (owns s d.owner = true) denied
      let ⟨_,h⟩ ← stepDomain d a
      return ⟨_,.alterDomain closed addr found own h⟩
  | ⟨ns,n,.createComposite decls⟩ => do
    let ⟨_i,addr,space⟩ ← creation s ns n true
    match h : decls.mapM (buildAttribute s) with
    | none => throw outside
    | some attrs =>
      let ⟨names⟩ ← need ((attrs.map (·.name)).Nodup) nameError
      let ⟨len⟩ ← need (attrs.length ≤ 1600) (invalid "composite.capacity" "Too many composite attributes")
      return ⟨_,.composite addr space h names len⟩
  | ⟨ns,n,.alterComposite a _⟩ => do
    let ⟨i,closed,addr⟩ ← resolution s ns n resolvedComposite
    match found : s.composites.find? (·.id == i) with
    | none => throw (if s.otherTypes.contains i then snapshot else nameError)
    | some c =>
      let ⟨own⟩ ← need (owns s c.owner = true) denied
      let ⟨clear⟩ ← need (c.independent = true) snapshot
      let ⟨_,h⟩ ← checkAttribute s c a
      return ⟨_,.alterComposite closed addr found own clear h⟩
  | ⟨ns,n,.storage setting⟩ => do
    let ⟨i,closed,addr⟩ ← resolution s ns n resolved
    match found : s.bases.find? (·.id == i) with
    | none => throw (if s.otherTypes.contains i then snapshot else nameError)
    | some b =>
      let err := invalid "type.storage" "The requested storage transition is unavailable for this base type"
      let ⟨known⟩ ← need (["plain","external","extended","main"].contains setting.toLower = true) err
      let ⟨fixed⟩ ← need ((b.length == -1 || setting.toLower == "plain") = true) err
      let ⟨plain⟩ ← need ((setting.toLower != "plain" || b.storage == "plain") = true) err
      let ⟨priv⟩ ← need ((b.storage != "plain" || setting.toLower == "plain" || s.superuser) = true) denied
      let ⟨own⟩ ← need (owns s b.owner = true) denied
      let ⟨clear⟩ ← need (b.noDomains = true) snapshot
      return ⟨_,.storage closed addr found own known fixed plain priv clear⟩

def check (input : Option State) (cmd : TypeDefinition) (fuel : Nat := 1024) : Except Failure (Certificate input cmd) := do
  if fuel == 0 then throw exhausted
  match hi : input with
  | none => throw snapshot
  | some s =>
    let ⟨before⟩ ← need (legal s = true) snapshot
    let ⟨r,h⟩ ← run s cmd
    let ⟨after⟩ ← need (legal r = true) snapshot
    return ⟨s,hi,before,r,h,after⟩
end SQLean.TypeDefinitionContract
