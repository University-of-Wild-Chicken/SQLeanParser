import SQLean.WithContract.NominalSpec
import SQLean.NotificationContract.Checker
import SQLean.ZippedProjection.Checker
import SQLean.WithContract.Checker
import SQLean.CatalogStatementContract.Writes
import SQLean.CatalogStatementContract.Checker

namespace SQLean.WithContract.Nominal
open Advanced SelectContract CatalogStatementContract.Rows

private def gap := unsupported "nominal_with" "The named-type writable WITH profile requires supported table projections, DELETE RETURNING and CTE membership predicates"

private def found {α : Type} (v : Option α) : Except Failure {x // v = some x} :=
  match v with | some x => .ok ⟨x,rfl⟩ | none => .error gap

private def pred (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv) (scope : RowScope)
    (env : Env) : (fuel : Nat) → (e : Option Advanced.Expr) → Except Failure {u // WhereValid p s params scope env e u}
  | 0,_ => .error exhausted
  | n+1,e => do
    match shape : e with
    | some (.inQuery l q) =>
      if h : membership scope env l q then return ⟨[], shape.symm ▸ WhereValid.membership h⟩ else throw gap
    | some (.binary op l r) =>
      if h : op = .and ∨ op = .or then
        let a ← pred p s params scope env n (some l)
        let b ← pred p s params scope env n (some r)
        return ⟨_, shape.symm ▸ WhereValid.logical h a.property b.property⟩
    | some (.unary .not arg) =>
      let a ← pred p s params scope env n (some arg)
      return ⟨_, shape.symm ▸ WhereValid.negate a.property⟩
    | _ => pure ()
    if let .ok c := CatalogStatementContract.Writes.jointPred p s params
        ⟨scope.scalar,namedColumn scope⟩ n e then return ⟨_,.registered c.property⟩
    let c ← CatalogStatementContract.Rows.checkPredicate p s params scope n e
    return ⟨_, .ordinary c.property⟩

private def checkJoinFilter (p : Profile) (s : Snapshot) (params : SelectContract.ParameterEnv)
    (t : RowScope) (j : Joint) (env : Env) (fuel : Nat) (cond : Option Advanced.Expr) :
    Except Failure {uses // JoinFilter p s params t j env cond uses} := do
  match h : cond with
  | some e =>
    if ok : antiMembership t env e then return ⟨[],h.symm ▸ JoinFilter.anti ok⟩
  | none => pure ()
  let pr ← CatalogStatementContract.Writes.jointPred p s params ⟨j.scalar,Joint.named t j⟩ fuel cond
  return ⟨_,.ordinary pr.property⟩

private def effectItems (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (scope : RowScope) :
    (fuel : Nat) → (items : List Advanced.SelectItem) →
      Except Failure {v : List Field × List Parameter // EffectItems p s ps scope items v.1 v.2}
  | _, [] => pure ⟨([],[]),.nil⟩
  | 0,_::_ => .error exhausted
  | n+1,item::rest => do
    let ⟨(out,uses),tail⟩ ← effectItems p s ps scope n rest
    match h : item with
    | .expression (.caseExpr none [(cond,.call ids args)] none) alias =>
      if ok : builtinName ids = some "pg_notify" ∧ alias.all NominalContract.nameOK = true then
        let test ← CatalogStatementContract.Writes.jointPred p s ps ⟨scope.scalar,namedColumn scope⟩ n (some cond)
        let t ← checkExprListCore NoSubqueries [] noSubqueryChecker n ps scope.scalar args
        let c ← checkCollationListCore NoSubqueries [] noSubqueryChecker n p ps scope.scalar args
        if matchTypes : t.types = c.types ∧ soleTextInputs (scalarInputs args t.types) [.text,.text] = true then
          let ⟨inputs,hc⟩ ← found (contextualCollations args t.types c.derivations (concreteCollationTargets [.text,.text]))
          if hm : (CollationDerivation.mergeList inputs).isSome then
            return ⟨(.void (alias.getD "case") true::out, test.val ++ t.uses ++ uses),by
              rw [h]; exact .notify ok.1 ok.2 test.property t.valid (matchTypes.1.symm ▸ c.valid)
                (soleTextInputs_sound matchTypes.2) hc hm tail⟩
          else throw gap
        else throw gap
      else throw gap
    | _ =>
      let ⟨fields,hp⟩ ← found (projections scope [item])
      return ⟨(fields++out,uses), .project hp tail⟩

private structure BodyResult (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : Env) (cmd : WithBody) where
  output : List Field
  uses : List Parameter
  valid : Body p s cat params env cmd output uses

private def analyzeBody (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : Env) : (fuel : Nat) → (cmd : WithBody) → Except Failure (BodyResult p s cat params env cmd)
  | 0,_ => .error exhausted
  | fuel+1,.query q => do
    match shape : q with
    | ⟨.set op all l r,[],false,terms,none,none,[],false⟩ =>
      let a ← analyzeBody p s cat params env fuel (.query l)
      let b ← analyzeBody p s cat params env fuel (.query r)
      if ok : (l.locking = [] ∧ r.locking = []) ∧ sameSetFields (op == .union && all) a.output b.output = true ∧ setOrdering a.output terms = true then
        return ⟨a.output, a.uses ++ b.uses, by rw [shape]; exact .set a.valid b.valid ok.1 ok.2.1 ok.2.2⟩
      else throw gap
    | ⟨.select ⟨items,some (.join .inner (.table n a [] ns) (.table c ca [] none) (.on onExpr)),cond,[],none,false,[]⟩,
        [],false,[],none,none,[],false⟩ =>
      if visible : ns.isSome || (fieldsAt env n).isNone then
        let ⟨t,ht⟩ ← found (baseScope s cat n ns a)
        let ⟨j,hj⟩ ← found (mixedJoint t env (some (.table c ca [] none)))
        let scope := CatalogStatementContract.Writes.Scope.mk j.scalar (Joint.named t j)
        let join ← CatalogStatementContract.Writes.jointPred p s params scope fuel (some onExpr)
        let filter ← checkJoinFilter p s params t j env fuel cond
        let ⟨out,ho⟩ ← found (jointReturning t j items)
        return ⟨out,join.val ++ filter.val,by rw [shape]; exact .joinCTE visible ht hj join.property filter.property ho⟩
      else throw gap
    | ⟨.select ⟨items,some (.table name alias [] none),cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      match hf : fieldsAt env name with
      | some fields =>
        if usable : !fields.isEmpty && (fields.map Field.name).Nodup && alias.all NominalContract.nameOK then
          if present : items ≠ [] then
            let scope := queryScope (alias.getD name) fields
            let ⟨(out,pu),hp⟩ ← effectItems p s params scope fuel items
            let w ← CatalogStatementContract.Writes.jointPred p s params ⟨scope.scalar,namedColumn scope⟩ fuel cond
            return ⟨out, pu ++ w.val, by rw [shape]; exact .effects hf usable present hp w.property⟩
          else throw gap
        else throw gap
      | none => pure ()
    | ⟨.select ⟨items,some (.derived sub alias [] false),cond,[],none,false,[]⟩,[],false,[],none,none,[],false⟩ =>
      if label : NominalContract.nameOK alias then
        let a ← analyzeBody p s cat params env fuel (.query sub)
        let ⟨out,ho⟩ ← found (projections (queryScope alias a.output) items)
        let w ← pred p s params (queryScope alias a.output) env fuel cond
        return ⟨out, a.uses ++ w.val, by rw [shape]; exact .derived a.valid label ho w.property⟩
      else throw gap
    | _ => pure ()
    if let .ok zipped := ZippedProjection.check p s params q then
      return ⟨zipped.output,zipped.uses,.zipped zipped.valid⟩
    if closed : parameterUnnest q then
      let c ← SetReturningContract.analyze fuel p cat params [] q
      return ⟨c.output.map Field.ordinary, c.uses, .sourceUnnest closed c.valid⟩
    match hc : cteProjection env q with
    | some output => return ⟨output,[],.fromCTE hc⟩
    | none => pure ()
    let ⟨f,hf⟩ ← found (projection? q)
    if visible : f.schema.isSome || (fieldsAt env f.source).isNone then
      let ⟨scope,hs⟩ ← found (baseScope s cat f.source f.schema f.alias)
      let ⟨out,ho⟩ ← found (projections scope f.items)
      let w ← pred p s params scope env fuel f.condition
      if sort : q.orderBy.all (fun term => (sortField scope out term).any Field.comparable) then
        let locks ← checkLocking scope.scalar false q.locking
        let bounds ← checkPaginationBounds p params q fuel
        return ⟨out, _, .query hf visible hs ho w.property sort locks.valid bounds.valid⟩
      else throw gap
    else throw gap
  | fuel+1,.delete d => do
    let ⟨scope,hs⟩ ← found (baseScope s cat d.table d.schema d.alias)
    if simple : d.usingSource = none then
      let ⟨out,ho⟩ ← found (baseReturning scope d.returning)
      match h : d.whereClause with
      | some (.inQuery l q) =>
        if membership scope env l q then pure () else
          let a ← analyzeBody p s cat params env fuel (.query q)
          if types : membershipResult scope l a.output then return ⟨out,_,.deleteIn hs simple h a.valid types ho⟩
          else throw gap
      | _ => pure ()
      let w ← pred p s params scope env fuel d.whereClause
      return ⟨out, _, .delete simple hs ho w.property⟩
    else
      let ⟨source,hi⟩ ← found (writeJoint scope env d.usingSource d.whereClause [])
      let w ← CatalogStatementContract.Writes.jointPred p s params ⟨source.scalar, Joint.named scope source⟩ fuel d.whereClause
      let ⟨out,ho⟩ ← found (jointReturning scope source d.returning)
      return ⟨out,_,.deleteUsing hs hi w.property ho⟩
  | fuel+1,.insert i => do
    if simple : i.onConflict = none then
      let ⟨scope,hs⟩ ← found (baseScope s cat i.table i.schema i.alias)
      match h : i.source with
      | .values (first::rest) =>
        let ⟨cols,hc⟩ ← found (CatalogStatementContract.Writes.targets scope.fields i.columns first.length)
        let vs ← CatalogStatementContract.Writes.checkTuples p s params .empty cols fuel (first::rest)
        let ⟨out,ho⟩ ← found (baseReturning scope i.returning)
        return ⟨out,_,.insertValues simple hs h hc vs.property ho⟩
      | .query _ =>
        if unmodified : i.overriding = none ∧ textShadow s = none then
          match hv : literalProjection i.source with
          | none => pure ()
          | some values =>
            let ⟨cols,hc⟩ ← found (CatalogStatementContract.Writes.targets scope.fields i.columns values.length)
            let vs ← CatalogStatementContract.Writes.checkValues p s params .empty fuel cols values
            let ⟨out,ho⟩ ← found (baseReturning scope i.returning)
            return ⟨out,_,.literals ⟨simple,unmodified⟩ hs hv hc vs.property ho⟩
        let ⟨src,hi⟩ ← found (cteInsertProjection env i.source)
        let ⟨cols,hc⟩ ← found (CatalogStatementContract.Writes.targets scope.fields i.columns src.values.length)
        let vs ← CatalogStatementContract.Writes.checkValues p s params ⟨src.source.scalar, namedColumn src.source⟩ fuel cols src.values
        let ⟨out,ho⟩ ← found (baseReturning scope i.returning)
        return ⟨out,_,.insertSelect simple hs hi hc vs.property ho⟩
      | _ => throw gap
    else throw gap
  | fuel+1,.update u => do
    let ⟨scope,hs⟩ ← found (baseScope s cat u.table u.schema u.alias)
    match hi : u.fromSource with
    | some (.derived q alias [] false) =>
      if name : NominalContract.nameOK alias then
        let inner ← analyzeBody p s cat params env fuel (.query q)
        let ⟨source,hj⟩ ← found (mixedJoint scope [(alias,inner.output)] (some (.table alias)))
        let ⟨cols,hc⟩ ← found (CatalogStatementContract.Writes.targets scope.fields
          (u.assignments.map (·.column)) u.assignments.length)
        let ws := CatalogStatementContract.Writes.Scope.mk source.scalar (Joint.named scope source)
        let vals ← CatalogStatementContract.Writes.checkValues p s params ws fuel cols (u.assignments.map (·.value))
        let w ← CatalogStatementContract.Writes.jointPred p s params ws fuel u.whereClause
        let ⟨out,ho⟩ ← found (jointReturning scope source u.returning)
        return ⟨out,_,.updateDerived hs hi name inner.valid hj hc vals.property w.property ho⟩
      else throw gap
    | _ => pure ()
    let ⟨source,hi⟩ ← found (writeJoint scope env u.fromSource u.whereClause (u.assignments.map (·.value)))
    let ⟨cols,hc⟩ ← found (CatalogStatementContract.Writes.targets scope.fields
      (u.assignments.map (·.column)) u.assignments.length)
    let values ← CatalogStatementContract.Writes.checkValues p s params
      ⟨source.scalar, Joint.named scope source⟩ fuel cols (u.assignments.map (·.value))
    let w ← CatalogStatementContract.Writes.jointPred p s params ⟨source.scalar, Joint.named scope source⟩ fuel u.whereClause
    let ⟨out,ho⟩ ← found (jointReturning scope source u.returning)
    return ⟨out,_,.updateMixed hs hi hc values.property w.property ho⟩

private structure Bound (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (env : Env) (bs : List WithBinding) where
  visible : Env
  uses : List Parameter
  valid : Bindings p s cat params env bs visible uses

private def bindAll (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv) :
    (fuel : Nat) → (env : Env) → (bs : List WithBinding) → Except Failure (Bound p s cat params env bs)
  | _, env, [] => .ok ⟨env,[],.nil⟩
  | 0, _, _::_ => .error exhausted
  | n+1, env, h::t => do
    let b ← analyzeBody p s cat params env n h.body
    let ⟨cols,hn⟩ ← found (aliases h.columns b.output)
    let rest ← bindAll p s cat params n ((h.name,cols)::env) t
    return ⟨rest.visible,_,.cons b.valid hn rest.valid⟩

def check (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : WithStatement) (fuel : Nat) : Except Failure (Certificate p s cat params cmd) := do
  if fuel == 0 then throw exhausted
  if env : WellFormedEnvironment cat params ∧ CatalogStatementContract.Declared s cat params ∧ CollationEnvironment p cat then
    if names : cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧
        cmd.bindings.all (fun b => NominalContract.nameOK b.name) = true then
      let b ← bindAll p s cat params fuel [] cmd.bindings
      let body ← analyzeBody p s cat params b.visible fuel cmd.body
      if order : ParameterOrder (b.uses ++ body.uses) then
        return ⟨body.output,_,env.1,env.2.1,env.2.2,names,b.visible,b.uses,body.uses,b.valid,body.valid,rfl,order⟩
      else throw (invalid "parameter_notation" "Expected consistent parameter notation across WITH bodies")
    else throw gap
  else throw gap

def checkStandalone (p : Profile) (s : Snapshot) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (cmd : Advanced.Statement) (fuel : Nat) : Except Failure (Standalone p s cat params cmd) := do
  if fuel == 0 then throw exhausted
  if env : WellFormedEnvironment cat params ∧ CatalogStatementContract.Declared s cat params ∧ CollationEnvironment p cat then
    let ⟨body,hb⟩ ← found (standalone? cmd)
    let b ← analyzeBody p s cat params [] fuel body
    if order : ParameterOrder b.uses then
      return ⟨b.output,b.uses,env.1,env.2.1,env.2.2,⟨body,hb,b.valid⟩,order⟩
    else throw (invalid "parameter_notation" "Expected consistent parameter notation")
  else throw gap

namespace Refusal

private def failure? (p : Profile) (s : Snapshot) (cat : Catalog) (env : Env)
    (fuel : Nat) (body : WithBody) :
    Option {issue // Failed InitialCatalog.routineNames p s cat env body issue} := do
  match shape : body with
  | .query ⟨.set op all l r,[],false,[],none,none,[],false⟩ =>
    if present : l.locking ≠ [] ∨ r.locking ≠ [] then
      let a ← (analyzeBody p s cat [] env fuel (.query l)).toOption
      let b ← (analyzeBody p s cat [] env fuel (.query r)).toOption
      if types : sameSetFields (op == .union && all) a.output b.output then
        return ⟨.setLock,by rw [shape]; exact .locked a.valid b.valid present types⟩
      else none
    else none
  | _ =>
    match result : transform InitialCatalog.routineNames s cat env body with
    | .error issue => return ⟨issue,.step result⟩
    | .ok _ => none

private def first? (p : Profile) (s : Snapshot) (cat : Catalog) (body : WithBody) :
    Nat → (env : Env) → (bs : List WithBinding) →
      Option {issue // First InitialCatalog.routineNames p s cat env bs body issue}
  | 0,_,_ => none
  | n+1,env,[] => do
    let x ← failure? p s cat env n body
    return ⟨x.val, .final x.property⟩
  | n+1,env,h::t => do
    match analyzeBody p s cat [] env n h.body with
    | .error (.inconclusive _) => none
    | .error _ =>
      let x ← failure? p s cat env n h.body
      return ⟨x.val,.head x.property⟩
    | .ok b =>
      match shape : aliases h.columns b.output with
      | none => none
      | some cols =>
        if read : readable h.body = (!cols.isEmpty) then
          let x ← first? p s cat body n ((h.name,cols)::env) t
          return ⟨x.val,.next b.valid shape read x.property⟩
        else none

private def invalid? (p : Profile) (s : Snapshot) (cat : Catalog) (stmt : Advanced.Statement)
    (fuel : Nat) : Option {issue // Invalid InitialCatalog.routineNames p s cat stmt issue} := do
  match shape : stmt with
  | .withStatement cmd =>
    if names : cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧
        cmd.bindings.all (fun b => NominalContract.nameOK b.name) = true then
      let x ← first? p s cat cmd.body fuel [] cmd.bindings
      return ⟨x.val,by rw [shape]; exact .ctes names x.property⟩
    else none
  | _ =>
    guard (handlesStandalone cat stmt)
    match h : standalone? stmt with
    | none => none
    | some body =>
      let x ← failure? p s cat [] fuel body
      return ⟨x.val,.simple h x.property⟩

/-- This fallback requires all registered identities, a complete set of stock function
names for guarding functional projection, and an empty parameter environment. -/
def check? (p : Profile) (s : Snapshot) (cat : Catalog) (stmt : Advanced.Statement) (fuel : Nat) :
    Option {state // Rejected InitialCatalog.routineNames p s cat stmt state} := do
  guard (fuel > 0 && CatalogStatementContract.applies cat [])
  if env : WellFormedEnvironment cat [] ∧ CatalogStatementContract.Declared s cat [] ∧ CollationEnvironment p cat then
    let x ← invalid? p s cat stmt fuel
    match state : x.val.state with
    | none => none
    | some code => return ⟨code,env.1,env.2.1,env.2.2,x.val,x.property,state⟩
  else none

def diagnostic (state : String) : Diagnostic :=
  ⟨"postgresql." ++ state, match state with
    | "22P02" => "The literal is absent from the selected enum's labels"
    | "42804" => "The expression type cannot be assigned to the target column"
    | "42883" => "The operand types have no matching comparison operator"
    | "42803" => "An aggregate is not allowed in RETURNING"
    | "42702" => "More than one visible field matches the column reference"
    | "42712" => "The same relation name is visible twice"
    | "42703" => "The column is absent from the visible row descriptors"
    | "42P01" => "The relation name is absent from the visible namespace"
    | _ => "A writable CTE without RETURNING or a locked set operand cannot supply this query"⟩

end Refusal

def checkReadOnly? (p : Profile) (s : Snapshot) (cat : Catalog) (q : Advanced.Query) (fuel : Nat) :
    Option (ReadOnlyDecision InitialCatalog.routineNames p s cat q) := do
  guard ((textShadow s).isNone)
  match shape : readOnly? cat q with
  | none => none
  | some cmd =>
    match check p s cat [] cmd fuel with
    | .ok cert => return .accepted shape cert
    | .error (.inconclusive _) => none
    | .error _ =>
      let refusal ← Refusal.check? p s cat (.withStatement cmd) fuel
      return .refused shape refusal.val refusal.property

end SQLean.WithContract.Nominal

namespace SQLean.WithContract
open Advanced SelectContract

inductive Evidence (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (registry : Option NominalContract.Snapshot) (cmd : WithStatement) where
  | notification (proof : NotificationContract.Valid p cat params registry cmd)
  | ordinary (cert : Certificate p cat params cmd registry)
  | nominal (registered : registry = some s) (cert : Nominal.Certificate p s cat params cmd)

def Evidence.fields : Evidence p cat params registry cmd → List CatalogStatementContract.Rows.Field
  | .notification _ => []
  | .ordinary c => c.output.map CatalogStatementContract.Rows.Field.ordinary
  | .nominal _ c => c.output

def checkRegistered (p : Profile) (cat : Catalog) (params : SelectContract.ParameterEnv)
    (registry : Option NominalContract.Snapshot) (cmd : WithStatement) (fuel : Nat := 1024) :
    Except Failure (Evidence p cat params registry cmd) := do
  if let .ok proof := NotificationContract.check p cat params registry fuel cmd then return .notification proof.down
  if CatalogStatementContract.applies cat params then
    if h : registry.isSome then
      let s := registry.get h
      match Nominal.check p s cat params cmd fuel with
      | .ok c => return .nominal (Option.some_get h).symm c
      | .error (.inconclusive d) => throw (.inconclusive d)
      | .error _ => pure ()
  return .ordinary (← check p cat params cmd fuel registry)

end SQLean.WithContract
