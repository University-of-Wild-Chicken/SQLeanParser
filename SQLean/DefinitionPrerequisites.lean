import SQLean.CallableDefinitionContract.Spec
import SQLean.TypeDefinitionContract.Spec
import SQLean.TableNamespace

/-! PostgreSQL 16 definition prerequisites. The universal refusals below
eliminate every successful transition of the detailed contracts. A smaller
name inventory can then select the first diagnostic. Shell creation records
only the new type identity. No fresh backend OID is guessed. -/
namespace SQLean.DefinitionPrerequisites
open Advanced

private theorem prior {α β : Type} {x : BaseTypeContract.Result α}
    {k : α → BaseTypeContract.Result β} {v : β} (ok : (x >>= k) = .ok v) :
    ∃ y, x = .ok y ∧ k y = .ok v := by
  cases x with
  | ok y => exact ⟨y,rfl,ok⟩
  | error => cases ok

open CallableDefinitionContract in
inductive Missing : CallableDefinition → Prop where
  | implementation (h : implementationOption opts = none) :
      Missing (.operator path opts)
  | stateType (h : get (aggregateOptions opts) "stype" = none) :
      Missing (.aggregate replace path args opts)
  | transition (h : get (aggregateOptions opts) "sfunc" = none) :
      Missing (.aggregate replace path args opts)

open CallableDefinitionContract in
theorem Missing.impossible {cmd : CallableDefinition} (bad : Missing cmd) (s out : State) :
    ¬ Transition s cmd out := by
  intro step
  cases step with
  | operator _ ok =>
    cases bad with
    | implementation absent =>
      obtain ⟨_,_,next⟩ := prior ok
      obtain ⟨⟨_,_⟩,_,next⟩ := prior next
      obtain ⟨_,props,_⟩ := prior next
      obtain ⟨⟨_,_⟩,_,required⟩ := prior props
      rw [absent] at required
      cases required
  | aggregate _ ok =>
    obtain ⟨_,args,_⟩ := prior ok
    obtain ⟨_,_,checked⟩ := prior args
    obtain ⟨_,_,flags⟩ := prior checked
    obtain ⟨_,_,required⟩ := prior flags
    cases bad with
    | stateType absent =>
      rw [absent] at required
      cases required
    | transition absent =>
      split at required
      · obtain ⟨_,fn,_⟩ := prior required
        rw [absent] at fn
        cases fn
      · cases required

def unidentified (o : DefinitionOption) : Bool :=
  o.name != "storage" && !BaseTypeContract.supportSetting o.name

open BaseTypeContract in
theorem unknownSetting {first : DefinitionOption} (bad : unidentified first = true)
    (s out : State) (path : List Name) (rest : List DefinitionOption) :
    ¬ Transition s ⟨path,.settings (first :: rest)⟩ out := by
  intro step
  cases step with
  | settings _ ok _ =>
    simp [unidentified] at bad
    obtain ⟨_,checked,_⟩ := prior ok
    simp [List.foldlM,settingStep,bad.1,bad.2] at checked
    cases checked

def definitionOptions (opts : List DefinitionOption) : List DefinitionOption :=
  let opts := opts.map fun o => if o.name == "analyse" then {o with name := "analyze"} else o
  opts.filter fun o => BaseTypeContract.recognized.contains o.name

open BaseTypeContract in
/-- A nonempty definition containing only ignored attributes cannot
complete a type even if the target is an existing shell. -/
theorem missingIO {opts : List DefinitionOption} (absent : definitionOptions opts = [])
    (s out : State) (path : List Name) :
    ¬ Transition s ⟨path,.define opts⟩ out := by
  intro step
  cases step with
  | define _ _ ok _ _ =>
    unfold definitionOptions at absent
    unfold define at ok
    dsimp only at absent ok
    rw [absent] at ok
    cases ok

abbrev Id := TypeDefinitionContract.Id
abbrev Types := TypeDefinitionContract.State

def identity (t : BaseTypeContract.TypeRow) : Id := ⟨t.schema,t.name⟩

open BaseTypeContract in
/-- Forgetting the physical OID in a detailed shell creation preserves
the old names and appends exactly one undefined type of the same owner. -/
theorem shell_names {s out : State} {path : List Name}
    (step : Transition s ⟨path,.shell⟩ out) :
    ∃ ns name, creation s path = .ok (ns,name) ∧
      out.types.map identity = s.types.map identity ++ [⟨ns.name,name⟩] ∧
      out.types.any (fun t => decide (identity t = ⟨ns.name,name⟩) && t.owner == s.actor && !t.defined) := by
  cases step with
  | shell target _ alloc =>
    unfold allocate at alloc
    split at alloc
    · cases alloc
      exact ⟨_,_,target,by simp [identity,shell],by simp [identity,shell]⟩
    · cases alloc

/-- The complete type-definition inventory carries owner and privilege
facts. The lighter relation inventory closes type names only in its
registered namespaces and carries effective CREATE privileges. -/
inductive Inventory where
  | unspecified
  | types (state : Types)
  | tables (state : TableNamespace.State)
  deriving BEq

structure Input where
  data : Inventory
  database : Option Name

def Input.coherent (i : Input) : Bool :=
  i.database.all TableNamespace.idOK && match i.data with
    | .unspecified => true
    | .types s =>
      TypeDefinitionContract.legal s && s.creationSchema.all s.searchPath.contains &&
        s.usableSchemas.Nodup && s.createSchemas.Nodup && s.closedNames.Nodup &&
        (!s.superuser || s.schemas.all (fun ns => s.usableSchemas.contains ns && s.createSchemas.contains ns))
    | .tables s =>
      TableNamespace.wellFormed s && s.searchPath.contains s.creationSchema &&
        s.searchPath.contains "pg_catalog"

inductive Reason where
  | database | permission | namespace | absent | attribute | required | collision | noShell | io
  deriving BEq, DecidableEq

def Reason.state : Reason → String
  | .database => "0A000"
  | .permission => "42501"
  | .namespace => "3F000"
  | .absent => "42704"
  | .attribute => "42601"
  | .required => "42P13"
  | .collision | .noShell => "42710"
  | .io => "42P17"

inductive Defect where
  | implementation | stateType | transition | setting | io
  deriving BEq, DecidableEq

inductive Outcome where
  | reject (reason : Reason)
  | universal (problem : Defect)
  | shell (target : Id) (after : Types)
  | deferred
  deriving BEq

private def temporary (ns : Name) :=
  ns == "pg_temp" || ns.startsWith "pg_temp_" || ns.startsWith "pg_toast_temp_"

private def present (s : Types) (id : Id) : Bool :=
  s.domains.any (·.id == id) || s.composites.any (·.id == id) || s.bases.any (·.id == id)

private def isCross (i : Input) (db : Name) (next : Outcome) (unknown : Outcome) :=
  match i.database with
  | some here => if db == here then next else .reject .database
  | none => unknown

private def dispatch (i : Input) (path : List Name) (unknown : Outcome)
    (f : Option Name → Name → Outcome) : Outcome :=
  match path with
  | [n] => f none n
  | [ns,n] => f (some ns) n
  | [db,ns,n] => isCross i db (f (some ns) n) unknown
  | _ => unknown

private def cleanValue : DefinitionValue → Bool
  | .name [n] | .keyword n => TableNamespace.idOK n
  | .noneKeyword => true
  | _ => false

/-- Unrecognized aggregate options warn and are ignored. Avoid predicting
the final SQLSTATE when a recognized option may fail conversion first. -/
private def clearAggregate (o : DefinitionOption) : Bool :=
  if ["basetype","sfunc","sfunc1","stype","stype1"].contains o.name then
    o.value.any cleanValue
  else !["finalfunc","combinefunc","serialfunc","deserialfunc","msfunc",
    "minvfunc","mfinalfunc","finalfunc_extra","mfinalfunc_extra","finalfunc_modify",
    "mfinalfunc_modify","sortop","hypothetical","sspace","mstype","msspace",
    "initcond","initcond1","minitcond","parallel"].contains o.name

private def clearOperator (o : DefinitionOption) : Bool :=
  if ["leftarg","rightarg"].contains o.name then o.value.any cleanValue
  else !["function","procedure","commutator","negator","restrict","join",
          "hashes","merges","sort1","sort2","ltcmp","gtcmp"].contains o.name

private def simpleKeys (opts : List DefinitionOption) :=
  opts.all (fun o => TableNamespace.idOK o.name && o.name.toLower == o.name)

def omission : (c : CallableDefinition) → Option (Defect × PLift (Missing c))
  | .operator _ opts => do
    guard (simpleKeys opts && opts.all clearOperator)
    if h : CallableDefinitionContract.implementationOption opts = none then
      return (.implementation,⟨.implementation h⟩)
    none
  | .aggregate _ _ _ opts => do
    guard (simpleKeys opts && opts.all clearAggregate)
    let normalized := CallableDefinitionContract.aggregateOptions opts
    if h : CallableDefinitionContract.get normalized "stype" = none then
      return (.stateType,⟨.stateType h⟩)
    if h : CallableDefinitionContract.get normalized "sfunc" = none then
      return (.transition,⟨.transition h⟩)
    none

def callableName : CallableDefinition → List Name
  | .operator path _ | .aggregate _ path .. => path

def callable (i : Input) (cmd : CallableDefinition) (why : Defect) : Outcome :=
  let unclear := Outcome.universal why
  dispatch i (callableName cmd) unclear fun ns _ =>
    match i.data with
    | .unspecified => unclear
    | .types s =>
      match ns <|> s.creationSchema with
      | none => .reject .namespace
      | some n =>
        if temporary n then unclear
        else if !s.schemas.contains n then .reject .namespace
        else if !s.superuser && !s.createSchemas.contains n then .reject .permission
        else .reject .required
    | .tables s =>
      let n := ns.getD s.creationSchema
      if temporary n || !s.namespaces.contains n then unclear
      else if !s.createSchemas.contains n then .reject .permission
      else .reject .required

def setting (i : Input) (path : List Name) : Outcome :=
  let unclear := Outcome.universal .setting
  dispatch i path unclear fun ns name =>
    if ns.any temporary then unclear else
    match i.data with
    | .unspecified => unclear
    | .types s =>
      if ns.any (fun n => !s.schemas.contains n) then .reject .namespace
      else if !s.superuser && ns.any (fun n => !s.usableSchemas.contains n) then .reject .permission
      else if !s.closedNames.contains name then unclear
      else match TypeDefinitionContract.resolved s ns name with
        | none => .reject .absent
        | some target => if present s target then .reject .attribute else unclear
    | .tables s =>
      if ns.any (fun n => !s.searchPath.contains n) then unclear
      else if (ns.map List.singleton |>.getD s.searchPath).any (fun n => s.types.contains (n,name)) then unclear
      else .reject .absent

def addShell (s : Types) (id : Id) : Types := {s with otherTypes := s.otherTypes ++ [id]}

theorem addShell_names (s : Types) (id : Id) :
    TypeDefinitionContract.allTypeIds (addShell s id) = TypeDefinitionContract.allTypeIds s ++ [id] := by
  simp [TypeDefinitionContract.allTypeIds,addShell]

def create (i : Input) (path : List Name) (shellOnly : Bool) : Outcome :=
  match i.data with
  | .types s =>
    -- DefineType checks superuser authority before resolving the name.
    if !s.superuser then .reject .permission else
    dispatch i path .deferred fun ns name =>
      match ns <|> s.creationSchema with
      | none => .reject .namespace
      | some n =>
        let id : Id := ⟨n,name⟩
        if temporary n then .deferred
        else if !s.schemas.contains n then .reject .namespace
        else if !s.closedNames.contains name then .deferred
        else if (TypeDefinitionContract.allTypeIds s).contains id then
          if name.startsWith "_" || (!shellOnly && !present s id) then .deferred
          else .reject .collision
        else if s.otherRelations.contains id then .deferred
        else if !shellOnly then .reject .noShell
        else if n.startsWith "pg_" || n == "information_schema" then .deferred
        else if TypeDefinitionContract.legal (addShell s id) then .shell id (addShell s id)
        else .deferred
  | _ => .deferred

inductive Derives (i : Input) : Advanced.Statement → Outcome → Prop where
  | callable (defect : omission cmd = some (why,h)) :
      Derives i (.callableDefinition cmd) (callable i cmd why)
  | setting (unknown : unidentified o = true) (key : o.name.toLower = o.name) :
      Derives i (.baseType ⟨path,.settings (o :: rest)⟩) (setting i path)
  | shell : Derives i (.baseType ⟨path,.shell⟩) (create i path true)
  | noIO (absent : definitionOptions opts = [])
      (unresolved : create i path false = .deferred) :
      Derives i (.baseType ⟨path,.define opts⟩) (.universal .io)
  | define (refused : create i path false = .reject reason) :
      Derives i (.baseType ⟨path,.define opts⟩) (.reject reason)

/-- The abstract diagnostic is stronger than a list of observed failures.
It excludes a successor in every detailed catalog. -/
theorem Derives.callable_impossible {i cmd out} (d : Derives i (.callableDefinition cmd) out)
    (before after : CallableDefinitionContract.State) :
    ¬ CallableDefinitionContract.Transition before cmd after := by
  cases d with
  | @callable _ _ h _ => exact h.down.impossible before after

theorem Derives.setting_impossible {i path opts out} (d : Derives i (.baseType ⟨path,.settings opts⟩) out)
    (before after : BaseTypeContract.State) :
    ¬ BaseTypeContract.Transition before ⟨path,.settings opts⟩ after := by
  cases d with
  | setting unknown _ => exact unknownSetting unknown before after _ _

theorem Derives.io_impossible {i path opts}
    (d : Derives i (.baseType ⟨path,.define opts⟩) (.universal .io))
    (before after : BaseTypeContract.State) :
    ¬ BaseTypeContract.Transition before ⟨path,.define opts⟩ after := by
  cases d with
  | noIO absent _ => exact missingIO absent before after _

def derive? (i : Input) : (s : Advanced.Statement) → Option {out // Derives i s out}
  | .callableDefinition cmd =>
    match h : omission cmd with
    | some _ => some ⟨_,.callable h⟩
    | none => none
  | .baseType ⟨_,.settings (o :: _)⟩ => do
    if h : unidentified o then
      if lowered : o.name.toLower = o.name then
        return ⟨_,.setting h lowered⟩
    none
  | .baseType ⟨_,.shell⟩ => some ⟨_,.shell⟩
  | .baseType ⟨path,.define opts⟩ => do
    match status : create i path false with
    | .reject _ => return ⟨_,.define status⟩
    | .deferred =>
      guard (!opts.isEmpty && simpleKeys opts)
      if absent : definitionOptions opts = [] then
        return ⟨_,.noIO absent status⟩
      none
    | _ => none
  | _ => none

private theorem selected {i : Input} {path : List Name} {target after}
    {k : Option Name → Name → Outcome}
    (h : dispatch i path .deferred k = .shell target after) :
    ∃ ns n, k ns n = .shell target after := by
  unfold dispatch at h
  split at h
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩
  · unfold isCross at h
    split at h
    · split at h
      · exact ⟨_,_,h⟩
      · cases h
    · cases h
  · cases h

/-- Every affirmative registration depends on a superuser in a typed
namespace. Its legal successor conserves all prior identities and the
new name was provably free in the supplied closed set. -/
theorem Derives.registration {i path id after}
    (d : Derives i (.baseType ⟨path,.shell⟩) (.shell id after)) :
    ∃ s, i.data = .types s ∧ s.superuser = true ∧
      id.schema ∈ s.schemas ∧ id.name ∈ s.closedNames ∧
      (TypeDefinitionContract.allTypeIds s).contains id = false ∧
      TypeDefinitionContract.legal after = true ∧ after = addShell s id ∧
      TypeDefinitionContract.allTypeIds after = TypeDefinitionContract.allTypeIds s ++ [id] := by
  have h : create i path true = .shell id after := by
    generalize result : Outcome.shell id after = o at d
    cases d with
    | shell => rfl
  unfold create at h
  split at h
  next s hs =>
    split at h
    · cases h
    next auth =>
      obtain ⟨ns,name,e⟩ := selected h
      dsimp only at e
      split at e
      · cases e
      next n _ =>
        simp only [Bool.not_true,Bool.false_and,Bool.or_false,Bool.false_eq_true,ite_false] at e
        split at e
        · cases e
        split at e
        · cases e
        next schema =>
          split at e
          · cases e
          next closed =>
            split at e
            · split at e <;> cases e
            next free =>
              split at e
              · cases e
              split at e
              · cases e
              split at e
              next legal =>
                cases e
                simp at auth schema closed free
                exact ⟨s,hs,auth,schema,closed,free,legal,rfl,addShell_names _ _⟩
              · cases e
  · cases h

end SQLean.DefinitionPrerequisites
