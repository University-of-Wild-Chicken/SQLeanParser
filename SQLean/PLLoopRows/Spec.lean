import SQLean.PLMutationRows.Spec

/-! Record loops see the descriptor exposed by the outer SELECT. The
write, CTE aliases, SELECT labels and output variables are independent
scopes. A body proof checks assignments for *each* delivered tuple,
without a claim that at least one iteration will execute. -/
namespace SQLean.PLLoopRows
open Advanced SelectContract

structure Plan where
  variableName : Name
  command : PLMutationRows.Request
  transfers : List (Name × Name)

def source? : PLRowSource → Option MutationTree
  | .mutationRows tree => some tree
  | .statement body => CopyContract.Field.written? (.statement body)
  | .withCommand ⟨false,[h],.query q⟩ => do
    let m ← CopyContract.Field.written? (.statement h.body)
    let header := MutationCTE.mk h.name h.columns h.materialized none none
    return .common false [(header,m)] (.selectQuery q none)
  | _ => none

/-- Output assignments may occur in any order. Only the declared
record, populated by the current iteration, can supply field values. -/
def assignments? (record : Name) : PLProgram → Option (List (Name × Name))
  | .returnNextOutputs .done => some []
  | .assign n (.column (some r) field none) tail => do
    guard (r == record)
    return (n,field) :: (← assignments? record tail)
  | _ => none

structure Loop where
  variableName : Name
  outputs : List (Name × DataType)
  tree : MutationTree
  transfers : List (Name × Name)

def loop? : Advanced.Statement → Option Loop
  | .routine fn => do
    guard (fn.arguments.isEmpty && fn.defaults.isEmpty && fn.properties.isEmpty &&
      fn.typeColumns.isEmpty && fn.writtenTypes.isEmpty)
    let .table outputs := fn.result | none
    let .plpgsql (.declared [.recordVar record]
      (.forRows none [(target,none)] source body .done) .done) := fn.body | none
    let variables := record :: outputs.map Prod.fst
    guard (target == record && !outputs.isEmpty && !variables.contains "found" &&
      decide variables.Nodup && outputs.all (fun (_,ty) => ty == ⟨.int,[]⟩))
    return ⟨record,outputs,← source? source,← assignments? record body⟩
  | _ => none

def plan? (statement : Advanced.Statement) : Option Plan := do
  let l ← loop? statement
  let (tree,cte) ← PLMutationRows.unpack? l.tree
  let variables := l.variableName :: l.outputs.map Prod.fst
  guard (cte.all fun h => h.aliases.all (fun n => n != "found" && !variables.contains n))
  let cmd ← PLMutationRows.plan? ⟨l.outputs,.recordLoop l.variableName,tree,cte⟩
  return ⟨l.variableName,cmd,l.transfers⟩

/-- A CTE aliases RETURNING columns in order. The query may rename,
repeat, reorder or select a subset of the exposed columns. -/
def projectCommand? (cmd : PLMutationRows.Request) (returned : List OutputColumn) : Option (List OutputColumn) := do
  let some c := cmd.site.cte | return returned
  guard (c.aliases.length == returned.length)
  let source := c.aliases.zip returned
  c.items.mapM fun (n,label) => do
    let col ← source.lookup n
    return {col with name := label}

def project? (p : Plan) (returned : List OutputColumn) : Option (List OutputColumn) :=
  projectCommand? p.command returned

structure Source (profile : Profile) (ts rows : Catalog) (p : Plan) where
  write : PLMutationRows.Body profile ts rows p.command
  fields : List OutputColumn
  exposed : project? p write.columns = some fields
  distinct : (fields.map OutputColumn.name).Nodup

theorem Source.determined (a b : Source profile ts rows p) : a.fields = b.fields := by
  have h := a.exposed
  rw [a.write.unique b.write,b.exposed] at h
  exact (Option.some.inj h).symm

def Delivers (p : Plan) (fields : List OutputColumn) (step : Name × Name) : Prop :=
  p.command.site.locals.any (fun t => decide (t = (step.1,⟨.int,[]⟩))) = true ∧
    fields.any (fun c => decide (c.name = step.2 ∧ c.type.base = .int32)) = true

instance (p : Plan) (fields : List OutputColumn) (step : Name × Name) :
    Decidable (Delivers p fields step) := by
  unfold Delivers
  infer_instance

structure Certificate (profile : Profile) (ts rows : Catalog) (statement : Advanced.Statement) where
  returns : (loop? statement).any (fun l => CopyContract.producesRows l.tree) = true
  plan : Plan
  extracted : plan? statement = some plan
  source : Source profile ts rows plan
  complete : (plan.transfers.map Prod.fst).Perm (plan.command.site.locals.map Prod.fst)
  valid : ∀ step ∈ plan.transfers, Delivers plan source.fields step

/-- Every declared output at RETURN NEXT has a supplying record field
of the expected type. No output relies on a value from a prior pass. -/
theorem Certificate.supplied (c : Certificate profile ts rows statement)
    (out : Name) (declared : out ∈ c.plan.command.site.locals.map Prod.fst) :
    ∃ field ∈ c.source.fields, (out,field.name) ∈ c.plan.transfers ∧ field.type.base = .int32 := by
  obtain ⟨⟨dest,attr⟩,member,rfl⟩ := List.mem_map.mp (c.complete.mem_iff.mpr declared)
  obtain ⟨field,atRow,eq⟩ := List.any_eq_true.mp (c.valid _ member).2
  obtain ⟨same,ty⟩ := of_decide_eq_true eq
  exact ⟨field,atRow,by rw [same]; exact member,ty⟩

inductive Refutation (profile : Profile) (ts rows : Catalog) (statement : Advanced.Statement) where
  | noResult (l : Loop) (seen : loop? statement = some l) (none : CopyContract.producesRows l.tree = false)
  | target (p : Plan) (seen : plan? statement = some p)
      (absent : PLMutationRows.bound ts p.command = false)
  | field (p : Plan) (seen : plan? statement = some p) (source : Source profile ts rows p)
      (step : Name × Name) (read : step ∈ p.transfers)
      (absent : step.2 ∉ source.fields.map OutputColumn.name)

theorem Refutation.excludes (bad : Refutation profile ts rows statement) :
    ¬ Nonempty (Certificate profile ts rows statement) := by
  rintro ⟨⟨rowsOut,q,shaped,source,_,valid⟩⟩
  cases bad with
  | noResult l seen none => simp [seen,none] at rowsOut
  | target p found absent =>
    obtain rfl := Option.some.inj (found.symm.trans shaped)
    rw [source.write.resolves] at absent
    contradiction
  | field p found a step read absent =>
    obtain rfl := Option.some.inj (found.symm.trans shaped)
    obtain ⟨col,member,eq⟩ := List.any_eq_true.mp (valid step read).2
    have same := (of_decide_eq_true eq).1
    rw [a.determined source] at absent
    exact absent (List.mem_map.mpr ⟨col,member,same⟩)

end SQLean.PLLoopRows
