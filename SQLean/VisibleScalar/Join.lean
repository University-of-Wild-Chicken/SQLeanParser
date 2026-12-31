import SQLean.VisibleScalar.Correlated

/-! A join trace has one certified input scope for every ON expression
and another for the projected row. Each call retains the physical
namespace against which the overload was selected. -/
namespace SQLean.VisibleScalar.Join
open Advanced SelectContract Composition

def sites? {s : Snapshot} {scope : SelectContract.Scope} (events : Trace s scope) : Option (Calls s) :=
  events.mapM fun
    | .system b => some (.system scope b none)
    | _ => none

/-- For a generic expression error we may have lost the location of
the failing operand. Require an identified column before applying
the missing-column rule in a scope containing duplicate labels. -/
def failureCode? (task : Task) (code : String) : Option String := do
  if code != "42703" || task.duplicates.isEmpty then return code
  let arg := (systemArgument task.slot.expr).getD task.slot.expr
  guard (arg matches .column ..)
  return diagnostic task.duplicates arg code

/-- Preserve only values in the projection frame. ON checks precede
all target expressions. An error ends the trace at the failing operand. -/
inductive Run (s : Snapshot) (catalog : Catalog) :
    List Task → Answer (List Composition.Value) → Calls s → Prop where
  | done : Run s catalog [] (.ok []) []
  | nestedFailure (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (form : (existsLayer? task.slot.expr).isSome)
      (rejected : Correlated.Predicate s catalog [Correlated.taskNamespace scope task] task.slot.expr (some code) calls) :
      Run s catalog (task :: tail) (.error code) calls
  | nested (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (form : (existsLayer? task.slot.expr).isSome)
      (valid : Correlated.Predicate s catalog [Correlated.taskNamespace scope task] task.slot.expr none calls)
      (rest : Run s catalog tail result later) :
      Run s catalog (task :: tail) (result.map (Correlated.value task.slot.expr calls :: ·)) (calls ++ later)
  | notationFailure (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (computed : Correlated.notation? s scope task = some (calls,.error code)) :
      Run s catalog (task :: tail) (.error code) calls
  | notationCall (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (computed : Correlated.notation? s scope task = some (calls,.ok v))
      (rest : Run s catalog tail result later) :
      Run s catalog (task :: tail) (result.map (v :: ·)) (calls ++ later)
  | name (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (failure : prepare? s scope task = some (.error code))
      (reported : failureCode? task code = some reason) :
      Run s catalog (task :: tail) (.error reason) []
  | failed (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (shape : prepare? s scope task = some (.ok slot))
      (closed : s.extended.isEmpty || registrySafe s scope 256 slot.expr)
      (visits : Sequence s scope [slot] (.error code) events)
      (bindings : sites? events = some calls)
      (reported : failureCode? task code = some reason) :
      Run s catalog (task :: tail) (.error reason) calls
  | next (source : SourceValid .basicV37 catalog [] [] (some task.readFrom) scope [])
      (shape : prepare? s scope task = some (.ok slot))
      (closed : s.extended.isEmpty || registrySafe s scope 256 slot.expr)
      (visits : Sequence s scope [slot] (.ok [v]) events)
      (bindings : sites? events = some calls)
      (scalar : calls.all (fun c => !c.aggregate) = true)
      (rest : Run s catalog tail result later) :
      Run s catalog (task :: tail) (result.map (v :: ·)) (calls ++ later)

structure CheckedTasks (s : Snapshot) (catalog : Catalog) (ts : List Task) where
  answer : Answer (List Composition.Value)
  calls : Calls s
  proof : Run s catalog ts answer calls

def run? (s : Snapshot) (catalog : Catalog) :
    (ts : List Task) → Option (CheckedTasks s catalog ts)
  | [] => some ⟨_,_,.done⟩
  | task :: tail => do
    let src ← (checkSource 1024 .basicV37 catalog [] [] (some task.readFrom)).toOption
    if empty : src.uses = [] then
      have source := empty ▸ src.valid
      if form : (existsLayer? task.slot.expr).isSome then
        let ⟨reason,_,valid⟩ ← Correlated.check? s catalog 256 [Correlated.taskNamespace src.scope task] task.slot.expr
        match reason,valid with
        | some _,proof => return ⟨_,_,.nestedFailure source form proof⟩
        | none,proof =>
          let rest ← run? s catalog tail
          return ⟨_,_,.nested source form proof rest.proof⟩
      match computed : Correlated.notation? s src.scope task with
      | some (_,.error _) => return ⟨_,_,.notationFailure source computed⟩
      | some (_,.ok _) =>
        let rest ← run? s catalog tail
        return ⟨_,_,.notationCall source computed rest.proof⟩
      | none => pure ()
      match shape : prepare? s src.scope task with
      | none => none
      | some (.error code) =>
        match reported : failureCode? task code with
        | none => none
        | some _ => return ⟨_,_,.name source shape reported⟩
      | some (.ok slot) =>
        if closed : s.extended.isEmpty || registrySafe s src.scope 256 slot.expr then
          let ⟨answer,events,proof⟩ ← analyze? s src.scope [slot]
          match bindings : sites? events with
          | none => none
          | some calls =>
            match answer,proof with
            | .error code,proof =>
              match reported : failureCode? task code with
              | none => none
              | some _ => return ⟨_,_,.failed source shape closed proof bindings reported⟩
            | .ok [_],proof =>
              if scalar : calls.all (fun c => !c.aggregate) then
                let rest ← run? s catalog tail
                return ⟨_,_,.next source shape closed proof bindings scalar rest.proof⟩
              none
            | _,_ => none
        else none
    else none

def fill? (p : Plan) (vs : List Composition.Value) : Option Q :=
  p.projection.fill ((vs.drop p.source.conditions.length).map (·.term))

inductive Judgment (s : Snapshot) (catalog : Catalog) (q : Q) (p : Plan) :
    Calls s → Decision → Prop where
  | missingKey (key : p.source.missingKey = some name)
      (source : SourceValid .basicV37 catalog [] [] (some p.source.relation) scope [])
      (absent : scope.output.any (·.name == name) = false) :
      Judgment s catalog q p [] (.reject "42703")
  | error (keys : p.source.missingKey = none)
      (failure : Run s catalog p.tasks (.error code) calls) :
      Judgment s catalog q p calls (.reject code)
  | complete (keys : p.source.missingKey = none)
      (visits : Run s catalog p.tasks (.ok values) calls)
      (filled : fill? p values = some lifted)
      (order : sortConflict? s q = some false)
      (checked : SelectValid .basicV37 catalog [] lifted cols) :
      Judgment s catalog q p calls (groupedProjection q (calls.any CallSite.aggregate)
        (values.drop p.source.conditions.length) cols)

structure Certificate (schema : String) (q : Q) where
  snapshot : Snapshot
  supplied : decodeIncludingSystem schema = some snapshot
  catalog : Catalog
  tables : Advanced.decodeCatalogJson schema = .ok catalog
  environment : EnvironmentEvidence .basicV37 catalog []
  ordinary : SystemAttributeContract.ordinary catalog = true
  plan : Plan
  shape : plan? q = some plan
  calls : Calls snapshot
  decision : Decision
  valid : Judgment snapshot catalog q plan calls decision

def check? (schema : String) (q : Q) : Option (Certificate schema q) := do
  match shape : plan? q, supplied : decodeIncludingSystem schema, tables : Advanced.decodeCatalogJson schema with
  | some p,some s,.ok catalog =>
    let ⟨env⟩ ← (checkEnvironment .basicV37 catalog []).toOption
    if ordinary : SystemAttributeContract.ordinary catalog then
      match keys : p.source.missingKey with
      | some name =>
        let src ← (checkSource 1024 .basicV37 catalog [] [] (some p.source.relation)).toOption
        if ok : src.uses = [] ∧ src.scope.output.any (·.name == name) = false then
          return ⟨s,supplied,catalog,tables,env,ordinary,p,shape,_,_,.missingKey keys (ok.1 ▸ src.valid) ok.2⟩
        none
      | none =>
        let ⟨answer,calls,proof⟩ ← run? s catalog p.tasks
        match answer,proof with
        | .error _,proof => return ⟨s,supplied,catalog,tables,env,ordinary,p,shape,_,_,.error keys proof⟩
        | .ok vs,proof =>
          guard (!calls.isEmpty)
          match filled : fill? p vs, order : sortConflict? s q with
          | some lifted,some false =>
            let checked ← (SelectContract.checkQuery .basicV37 catalog [] lifted).toOption
            return ⟨s,supplied,catalog,tables,env,ordinary,p,shape,_,_,.complete keys proof filled order checked.valid⟩
          | _,_ => none
    else none
  | _,_,_ => none

end SQLean.VisibleScalar.Join
