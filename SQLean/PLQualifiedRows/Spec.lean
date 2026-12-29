import SQLean.PLLoopRows.Spec

/-! A cursor or FOR statement delivers SQL columns to a fixed set of
PL destinations. These destinations can be scalars, fields of an
initialized record, or fields of the implicit cursor-loop record. -/
namespace SQLean.PLQualifiedRows
open Advanced SelectContract

/-- Descriptors carried by SELECT INTO and table-free cursor queries. -/
structure LiteralRow where
  query : Advanced.Query
  names : List Name
  params : ParameterEnv

def literalRow? (q : Advanced.Query) : Option LiteralRow := do
  let .select sel := q.body | none
  guard (!sel.items.isEmpty && q == {body := .select {items := sel.items}})
  let names ← sel.items.mapM fun item => do
    let .expression (.literal (.int _)) alias := item | none
    return alias.getD "?column?"
  return ⟨q,names,[]⟩

def LiteralRow.Valid (p : Profile) (r : LiteralRow) : Prop :=
  ∃ cols, SelectValid p [] r.params r.query cols ∧ cols.map OutputColumn.name = r.names ∧
    cols.all (·.type.base == .int32) = true

inductive Destination where
  | scalars (targets : List Name)
  | fetch (cursor : Name) (bound : Bool) (targets : List Name)
  | record (cursor record : Name) (reads : List (Name × Name))
  | fields (record : Name) (initial : LiteralRow) (targets direct : List Name)
      (reads : List (Name × Name))

def Destination.variables : Destination → List Name
  | .scalars _ => []
  | .fetch c .. => [c]
  | .record c r .. => [c,r]
  | .fields r .. => [r]

/-- Positional destinations, or the descriptor itself for an implicit
record. No field assignment changes the initialized record's shape. -/
def Destination.slots (d : Destination) (labels : List Name) : List Name :=
  match d with
  | .scalars ns | .fetch _ _ ns | .fields _ _ ns .. => ns
  | .record .. => labels

def Destination.visible (d : Destination) (outputs labels : List Name) : List Name :=
  match d with
  | .scalars .. | .fetch .. => outputs
  | .fields _ initial _ direct _ => initial.names ++ direct
  | .record .. => labels

def Destination.moves : Destination → List (Name × Name)
  | .scalars ns | .fetch _ _ ns => ns.map (fun n => (n,n))
  | .record _ _ reads => reads
  | .fields _ _ _ direct reads => reads ++ direct.map (fun n => (n,n))

def Destination.Initialized (p : Profile) : Destination → Prop
  | .fields _ initial .. => initial.Valid p
  | _ => True

/-- A single integer cursor argument is checked separately from the
cursor query. Only references to that formal are translated to $1.
Neither a table nor an outer variable can supply a value here. -/
private def formalValue? (name : Name) : Advanced.Expr → Option Advanced.Expr
  | .literal (.int n) => some (.literal (.int n))
  | .column none n none => if n == name then some (.parameter (.numbered 1)) else none
  | .binary op a b => do
    guard ([BinOp.add,.sub,.mul].contains op)
    return .binary op (← formalValue? name a) (← formalValue? name b)
  | _ => none

private def formalQuery? (name : Name) (q : Advanced.Query) : Option LiteralRow := do
  let .select sel := q.body | none
  guard (!sel.items.isEmpty && q == {body := .select {items := sel.items}})
  let items ← sel.items.mapM fun item => do
    let .expression expr (some n) := item | none
    return (Advanced.SelectItem.expression (← formalValue? name expr) (some n),n)
  return ⟨{body := .select {items := items.map Prod.fst}},items.map Prod.snd,[⟨1,⟨.int,[]⟩,true⟩]⟩

inductive Context where
  | plain
  | argument (formal : Name) (actual normalized : LiteralRow)
  | shadow (outer : Bool) (other : LiteralRow)

def Context.Checked (p : Profile) : Context → Prop
  | .plain => True
  | .argument _ actual _ | .shadow _ actual => actual.Valid p

structure Consumer where
  label : Option Name
  refs : List (Option Name × Name)
  destination : Destination
  source : PLRowSource
  context : Context

private def act? : PLProgram → Option ((Option Name × Name) × PLQualifiedCursor × PLProgram)
  | .cursorAction c a t => some ((none,c),.action a,t)
  | .qualifiedCursor b c a t => some ((some b,c),a,t)
  | .openQuery n scroll q t => some ((none,n),.openFor scroll (.statement (.query q)),t)
  | .openRows n scroll q t => some ((none,n),.openFor scroll q,t)
  | _ => none

/-- Bound OPEN and OPEN FOR have different source rules. In this
straight-line fragment the cursor stays live until the sole CLOSE. -/
private def fetch? (name : Name) (bound : Option PLRowSource) (body : PLProgram) : Option Consumer := do
  let (opened,cmd,next) ← act? body
  let src ← match bound,cmd with
    | some q,.action .openCursor => some q
    | none,.openFor scroll q => if scroll == some true then none else some q
    | _,_ => none
  let some (fetched,.action (.fetch .next targets),tail) := act? next | none
  let some (closed,.action .closeCursor,.returnNextOutputs .done) := act? tail | none
  return ⟨none,[opened,fetched,closed],.fetch name bound.isSome targets,src,.plain⟩

private def actual? (formals : List (Name × DataType)) (src : PLRowSource)
    (args : List CallArgument) : Option Context := do
  if formals.isEmpty && args.isEmpty then return .plain
  let [(name,⟨.int,[]⟩)] := formals | none
  let .statement (.query q) := src | none
  let arg ← match args with
    | [.positional e] => some e
    | [.named n e .assignment] => if n == name then some e else none
    | _ => none
  let actual ← literalRow? {body := .select {items := [.expression arg (some name)]}}
  return .argument name actual (← formalQuery? name q)

private def cursor? (formals : List (Name × DataType)) (c : Name) (scroll : Option Bool) (src : PLRowSource)
    (body : PLProgram) : Option Consumer := do
  guard (scroll != some true)
  match body with
  | .forCursor label r n loop .done args =>
    return ⟨label,[(none,n)],.record c r (← PLLoopRows.assignments? r loop),src,← actual? formals src args⟩
  | .forQualifiedCursor label r b n loop .done args =>
    return ⟨label,[(some b,n)],.record c r (← PLLoopRows.assignments? r loop),src,← actual? formals src args⟩
  | _ => do
    guard formals.isEmpty
    fetch? c (some src) body

private def fieldLoop? (r : Name) (init : LiteralRow) (label : Option Name)
    (targets : List PLLoopTarget) (src : PLRowSource) (loop : PLProgram) : Option Consumer := do
  let reads ← PLLoopRows.assignments? r loop
  let direct ← targets.filterMapM fun t => do
    if t.field.isSome then return none
    guard t.blockName.isNone
    return some t.name
  -- Do not identify a scalar target with a same-spelled record field.
  -- A direct scalar is itself one of the RETURN NEXT deliveries.
  guard (decide init.names.Nodup && direct.all (fun n =>
    !init.names.contains n && reads.all (·.2 != n)))
  let refs := targets.filterMap fun t => t.field.map (fun _ => (t.blockName,t.name))
  let slots := targets.map fun t => t.field.getD t.name
  return ⟨label,refs,.fields r init slots direct reads,src,.plain⟩

private def consumer? : List PLDeclaration → PLProgram → Option Consumer
  | [],.forQuery label ns q (.returnNextOutputs .done) .done =>
    some ⟨label,[],.scalars ns,.statement (.query q),.plain⟩
  | [],.forRows label targets src (.returnNextOutputs .done) .done => do
    guard (targets.all (·.2.isNone))
    return ⟨label,[],.scalars (targets.map Prod.fst),src,.plain⟩
  | [.recordVar r],.intoRows q false [dest] tail => do
    guard (dest == r)
    let init ← literalRow? q
    match tail with
    | .forQualifiedRows label ts src loop .done => fieldLoop? r init label ts src loop
    | .forRows label ts src loop .done =>
      fieldLoop? r init label (ts.map fun t => ⟨none,t.1,t.2⟩) src loop
    | _ => none
  | [.cursor a sa qa []],.declared [.cursor b sb qb []] body .done => do
    -- The inner block has no label. Its same-named declaration wins
    -- exactly for an unqualified FOR. Check the unused query as well.
    guard (a == b && sa != some true && sb != some true)
    let outer ← match body with
      | .forCursor .. => some false
      | .forQualifiedCursor .. => some true
      | _ => none
    let (selected,other) := if outer then (qa,qb) else (qb,qa)
    let k ← cursor? [] a none (.statement (.query selected)) body
    return {k with context := .shadow outer (← literalRow? other)}
  | [.cursor c sc q params],body => cursor? params c sc (.statement (.query q)) body
  | [.cursorStatement c sc src []],body => cursor? [] c sc src body
  | [.scalar ⟨n,ty,false,false,none⟩],body => do
    let ⟨.named ns "refcursor",[]⟩ := ty | none
    guard (ns.all (· == "pg_catalog"))
    fetch? n none body
  | _,_ => none

inductive Input where
  | read (query : LiteralRow)
  | write (request : PLMutationRows.Request)
  | command (tree : MutationTree)

def Input.returns : Input → Bool
  | .command tree => CopyContract.producesRows tree
  | _ => true

structure Plan where
  blockName : Option Name
  outputs : List Name
  consumer : Consumer
  input : Input

private def input? (outputs : List (Name × DataType)) (k : Consumer) : Option Input := do
  if let .argument _ _ normalized := k.context then return .read normalized
  if let .statement (.query q) := k.source then return .read (← literalRow? q)
  let (write,cte) ← PLMutationRows.unpack? (← PLLoopRows.source? k.source)
  if cte.isNone && (write matches .update .. | .insert .. | .delete .. | .merge ..) &&
      !CopyContract.producesRows write then return .command write
  let variables := k.destination.variables
  let names := "found" :: variables ++ outputs.map Prod.fst
  guard (cte.all fun c => c.aliases.all (fun n => !names.contains n))
  return .write (← PLMutationRows.plan? ⟨outputs,.iteration variables,write,cte⟩)

def plan? (statement : Advanced.Statement) : Option Plan := do
  let .routine fn := statement | none
  guard (fn.arguments.isEmpty && fn.defaults.isEmpty && fn.properties.isEmpty &&
    fn.typeColumns.isEmpty && fn.writtenTypes.isEmpty)
  let .table outputs := fn.result | none
  guard (!outputs.isEmpty && outputs.all fun (_,ty) => ty == ⟨.int,[]⟩)
  let .plpgsql program := fn.body | none
  let (blockName,decls,body) := match program with
    | .namedBlock label ds b .done => (some label,ds,b)
    | .declared ds b .done => (none,ds,b)
    | b => (none,[],b)
  let k ← consumer? decls body
  let ns := outputs.map Prod.fst
  let added := match k.context with | .argument n .. => [n] | _ => []
  let names := "found" :: added ++ k.destination.variables ++ ns ++ blockName.toList ++ k.label.toList
  guard (decide names.Nodup && !names.contains fn.name)
  return ⟨blockName,ns,k,← input? outputs k⟩

def Plan.dest (h : Plan) := h.consumer.destination

/-- Each cursor operation and each record-field destination resolves to
the same declaration. A written qualifier must name its declaring block,
even inside a labeled FOR. -/
def Plan.owner (h : Plan) : Option Name :=
  match h.dest with
  | .scalars _ => none
  | .fetch c .. | .record c .. => some c
  | .fields r .. => some r

def Plan.Resolved (h : Plan) : Prop :=
  ∀ ref ∈ h.consumer.refs, h.owner = some ref.2 ∧ (ref.1 = none ∨ ref.1 = h.blockName)

instance (h : Plan) : Decidable h.Resolved := by unfold Plan.Resolved; infer_instance

inductive Source (p : Profile) (ts rows : Catalog) : Input → List Name → Type where
  | read (r : LiteralRow) (valid : r.Valid p) : Source p ts rows (.read r) r.names
  | write (cmd : PLMutationRows.Request) (body : PLMutationRows.Body p ts rows cmd)
      (cols : List OutputColumn) (exposed : PLLoopRows.projectCommand? cmd body.columns = some cols)
      (typed : cols.all (·.type.base == .int32) = true) :
      Source p ts rows (.write cmd) (cols.map OutputColumn.name)

theorem Source.determined (a : Source p ts rows input left) (b : Source p ts rows input right) :
    left = right := by
  cases a with
  | read => cases b; rfl
  | write cmd a xs ha =>
    cases b with
    | write _ b ys hb =>
      rw [a.unique b,hb] at ha
      rw [Option.some.inj ha]

def Input.bound (ts : Catalog) : Input → Bool
  | .read _ | .command _ => true
  | .write cmd => PLMutationRows.bound ts cmd

theorem Source.returns (a : Source p ts rows input labels) : input.returns = true := by
  cases a <;> rfl

theorem Source.present (a : Source p ts rows input labels) : input.bound ts = true := by
  cases a with
  | read => rfl
  | write _ b => exact b.resolves

def Plan.required (h : Plan) (labels : List Name) :=
  h.dest.slots labels ++ h.dest.moves.map Prod.snd

structure Certificate (p : Profile) (ts rows : Catalog) (statement : Advanced.Statement) where
  plan : Plan
  extracted : plan? statement = some plan
  resolved : plan.Resolved
  initial : plan.dest.Initialized p
  context : plan.consumer.context.Checked p
  labels : List Name
  source : Source p ts rows plan.input labels
  distinct : (plan.dest.slots labels).Nodup
  width : (plan.dest.slots labels).length = labels.length
  visible : ∀ n ∈ plan.required labels, n ∈ plan.dest.visible plan.outputs labels
  delivered : ∀ step ∈ plan.dest.moves, step.2 ∈ plan.dest.slots labels
  complete : (plan.dest.moves.map Prod.fst).Perm plan.outputs

theorem Certificate.qualified (c : Certificate p ts rows stmt) (b n : Name)
    (used : (some b,n) ∈ c.plan.consumer.refs) :
    c.plan.owner = some n ∧ c.plan.blockName = some b := by
  obtain ⟨same,never | label⟩ := c.resolved _ used
  · cases never
  · exact ⟨same,label.symm⟩

/-- A value reaches each output via an actual slot at the same position
as a supplied SQL column. This also handles a permuted target list. -/
theorem Certificate.supplied (c : Certificate p ts rows stmt) (out : Name) (decl : out ∈ c.plan.outputs) :
    ∃ slot label, (out,slot) ∈ c.plan.dest.moves ∧ label ∈ c.labels ∧
      (slot,label) ∈ (c.plan.dest.slots c.labels).zip c.labels := by
  obtain ⟨⟨target,slot⟩,atMove,rfl⟩ := List.mem_map.mp (c.complete.mem_iff.mpr decl)
  have mem := c.delivered _ atMove
  rw [← List.map_fst_zip (Nat.le_of_eq c.width)] at mem
  obtain ⟨⟨s,label⟩,atPair,eq⟩ := List.mem_map.mp mem
  exact ⟨slot,label,atMove,(List.of_mem_zip atPair).2,by
    change s = slot at eq
    rw [← eq]
    exact atPair⟩

inductive Refutation (p : Profile) (ts rows : Catalog) (statement : Advanced.Statement) where
  | noResult (h : Plan) (seen : plan? statement = some h) (missing : h.input.returns = false)
  | target (h : Plan) (seen : plan? statement = some h) (absent : h.input.bound ts = false)
  | field (h : Plan) (seen : plan? statement = some h) (labels : List Name)
      (source : Source p ts rows h.input labels)
      (name : Name) (needed : name ∈ h.required labels)
      (absent : name ∉ h.dest.visible h.outputs labels)

theorem Refutation.excludes (bad : Refutation p ts rows statement) :
    ¬ Nonempty (Certificate p ts rows statement) := by
  rintro ⟨c⟩
  cases bad with
  | noResult h seen missing =>
    obtain rfl := Option.some.inj (seen.symm.trans c.extracted)
    rw [c.source.returns] at missing
    contradiction
  | target h seen absent =>
    obtain rfl := Option.some.inj (seen.symm.trans c.extracted)
    rw [c.source.present] at absent
    contradiction
  | field h seen labels source name needed absent =>
    obtain rfl := Option.some.inj (seen.symm.trans c.extracted)
    obtain rfl := source.determined c.source
    exact absent (c.visible name needed)

end SQLean.PLQualifiedRows
