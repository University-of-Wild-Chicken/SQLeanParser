import SQLean.ScopedWithContract.Spec
import SQLean.CatalogStatementContract.Writes

namespace SQLean.ScopedWithContract
open Advanced SelectContract CatalogStatementContract.Rows

def profileName := "sqlean-pg16-scoped-writable-with-v0.1"
private def gap := unsupported "scoped_writable_with" "The scoped WITH profile requires supported input rows, expressions and registered predicates"
private def need (p : Prop) [Decidable p] : Except Failure (PLift p) := if h : p then .ok ⟨h⟩ else .error gap
private def found {α : Type} (v : Option α) : Except Failure {x // v = some x} :=
  match v with | some a => .ok ⟨a,rfl⟩ | none => .error gap

private def predicate (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State) (ns : Namespace) :
    (fuel : Nat) → (e : Option Advanced.Expr) → Except Failure {u // Predicate p s ps st ns e u}
  | 0,_ => .error exhausted
  | n+1,e => do
    if let .ok pr := CatalogStatementContract.Writes.jointPred p s ps (mixed ns) (n+1) e then return ⟨_,.base pr.property⟩
    match sh : e with
    | some (.binary op l r) =>
      let ⟨ok⟩ ← need (op = .and ∨ op = .or)
      let a ← predicate p s ps st ns n (some l)
      let b ← predicate p s ps st ns n (some r)
      return ⟨_,sh.symm ▸ Predicate.connect ok a.property b.property⟩
    | some expr =>
      let ⟨_,fn⟩ ← found (IndexInferenceContract.booleanFunction st (lookup ns) expr)
      return ⟨[],sh.symm ▸ Predicate.function fn⟩
    | none => throw gap

private structure Input (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (env : Env) (f : From) where
  ns : Namespace
  uses : List Parameter
  valid : Source p s cat ps st env f ns uses
private def source (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (env : Env) (f : From) (fuel : Nat) : Except Failure (Input p s cat ps st env f) := do
  match sh : f with
  | .table n a [] schema =>
    let ⟨r,h⟩ ← found (resolve s cat env n a schema)
    let ⟨ok⟩ ← need (safe [r] = true)
    return ⟨_,[],sh.symm ▸ Source.relation h ok⟩
  | .join k (.table n a [] sn) (.table m b [] sm) (.on e) =>
    let ⟨kind⟩ ← need (k = .inner ∨ k = .left)
    let ⟨l,hl⟩ ← found (resolve s cat env n a sn)
    let ⟨r,hr⟩ ← found (resolve s cat env m b sm)
    let ⟨ok⟩ ← need (safe [l,r] = true)
    let pr ← predicate p s ps st [l,r] fuel (some e)
    return ⟨_,_,sh.symm ▸ Source.join kind hl hr ok pr.property⟩
  | _ => throw gap

private structure One (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (win : Bool) (e : Advanced.Expr) where
  field : Field
  uses : List Parameter
  valid : Target p s ps ns win e field uses
private def target (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (win : Bool)
    (e : Advanced.Expr) (fuel : Nat) : Except Failure (One p s ps ns win e) := do
  match h : lookup ns e with
  | some _ => return ⟨_,[],.column h⟩
  | none => pure ()
  match shape : e with
  | .binary op l r =>
    match eq : CatalogStatementContract.Writes.enumCompare s ps (mixed ns) op l r with
    | some u => return ⟨_,u,shape.symm ▸ Target.comparison eq⟩
    | none => pure ()
  | .caseExpr none [(g,.rowNumber w)] (some .null) =>
    let ⟨enabled⟩ ← need (win = true)
    let cond ← CatalogStatementContract.Writes.jointPred p s ps (mixed ns) fuel (some g)
    let ⟨keys⟩ ← need ((WindowContract.keys w).all (fun k => WindowContract.keyNameSupported k &&
      (lookup ns (WindowContract.keyExpr k)).any Field.comparable) = true)
    return ⟨_,_,shape.symm ▸ Target.windowCase enabled cond.property keys⟩
  | _ => pure ()
  match ty : enumElse s e with
  | some t =>
    let v ← CatalogStatementContract.Writes.checkValue p s ps (mixed ns) fuel (.named ⟨"",t,true⟩) e
    return ⟨_,_,.enumCase ty v.property⟩
  | none => pure ()
  let col ← checkCompleteExpr fuel p ps (scalar ns) e
  match h : col.type with
  | some _ => return ⟨_,_,.ordinary (h ▸ col.valid) (h ▸ col.collationValid)⟩
  | none => throw gap
private structure Projection (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (win : Bool)
    (items : List Advanced.SelectItem) where
  fields : List Field
  uses : List Parameter
  valid : Items p s ps ns win items fields uses
private def project (p : Profile) (s : Snapshot) (ps : SelectContract.ParameterEnv) (ns : Namespace) (win : Bool) (fuel : Nat) :
    (is : List Advanced.SelectItem) → Except Failure (Projection p s ps ns win is)
  | [] => pure ⟨[],[],.nil⟩
  | .expression e a :: tail => do
    let ⟨ok⟩ ← need (a.all NominalContract.nameOK = true)
    let head ← target p s ps ns win e fuel
    let rest ← project p s ps ns win fuel tail
    return ⟨_,_,.cons ok head.valid rest.valid⟩
  | _ => .error gap
private structure Checked (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (env : Env) (cmd : WithBody) where
  fields : List Field
  uses : List Parameter
  valid : Body p s cat ps st env cmd fields uses
private def body (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (env : Env) (fuel : Nat) : (cmd : WithBody) → Except Failure (Checked p s cat ps st env cmd)
  | .query q => do
    match sh : q with
    | ⟨.select ⟨is,some f,cond,[],none,false,[]⟩,[],false,orders,_,_,locks,_⟩ =>
      let bound ← source p s cat ps st env f fuel
      let ⟨present⟩ ← need (is ≠ [])
      let out ← project p s ps bound.ns locks.isEmpty fuel is
      let filter ← predicate p s ps st bound.ns fuel cond
      let ⟨sorted⟩ ← need (orderOK bound.ns is out.fields orders = true)
      let ⟨coherent⟩ ← need ((locks.isEmpty || (bound.ns.length == 1 && bound.ns.all Relation.physical)) = true)
      let lk ← checkLocking (scalar bound.ns) false locks
      let pagination ← checkPaginationBounds p ps q fuel
      return ⟨_,_,.select sh bound.valid present out.valid filter.property sorted coherent lk.valid pagination.valid⟩
    | _ => throw gap
  | .update u => do
    match sh : u with
    | ⟨n,a,assigns,cond,results,schema,some (.table m b [] sm)⟩ =>
      let ⟨t,ht⟩ ← found (resolve s cat [] n a schema)
      let ⟨r,hr⟩ ← found (resolve s cat env m b sm)
      let ⟨ok⟩ ← need (safe [t,r] = true)
      let ⟨cs,hcs⟩ ← found (CatalogStatementContract.Writes.targets t.row.fields (assigns.map Advanced.Assignment.column) assigns.length)
      let writes ← CatalogStatementContract.Writes.checkValues p s ps (mixed [t,r]) fuel cs (assigns.map Advanced.Assignment.value)
      let filter ← predicate p s ps st [t,r] fuel cond
      let ⟨has⟩ ← need (results ≠ [])
      let out ← project p s ps [t,r] false fuel results
      return ⟨out.fields,writes.val ++ filter.val ++ out.uses,by rw [sh]; exact .update ht hr ok hcs writes.property filter.property has out.valid⟩
    | _ => throw gap
  | _ => .error gap
private structure Bound (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (env : Env) (bs : List WithBinding) where
  result : Env
  uses : List Parameter
  valid : Bindings p s cat ps st env bs result uses
private def bindings (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (fuel : Nat) (env : Env) : (bs : List WithBinding) → Except Failure (Bound p s cat ps st env bs)
  | [] => pure ⟨env,[],.nil⟩
  | ⟨name,[],_,cmd⟩::rest => do
    let value ← body p s cat ps st env fuel cmd
    let tail ← bindings p s cat ps st fuel ((name,value.fields)::env) rest
    return ⟨_,_,.cons value.valid tail.valid⟩
  | _ => .error gap

def check (p : Profile) (s : Snapshot) (cat : Catalog) (ps : SelectContract.ParameterEnv) (st : IndexInferenceContract.State)
    (cmd : WithStatement) (fuel : Nat := 1024) : Except Failure (Certificate p s cat ps st cmd) := do
  let ⟨env⟩ ← need (WellFormedEnvironment cat ps ∧ CatalogStatementContract.Declared s cat ps ∧ CollationEnvironment p cat)
  let ⟨shape⟩ ← need (st.builtinNamespace ∧ cmd.recursive = false ∧ cmd.bindings ≠ [] ∧ (cmd.bindings.map (·.name)).Nodup ∧ cmd.bindings.all (fun b => NominalContract.nameOK b.name))
  let ds ← bindings p s cat ps st fuel [] cmd.bindings
  let b ← body p s cat ps st ds.result fuel cmd.body
  let ⟨order⟩ ← need (ParameterOrder (ds.uses ++ b.uses))
  return ⟨b.fields,_,env,shape,⟨_,_,_,ds.valid,b.valid,rfl⟩,order⟩
end SQLean.ScopedWithContract
