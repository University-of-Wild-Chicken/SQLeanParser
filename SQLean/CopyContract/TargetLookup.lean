import SQLean.CopyContract.Prerequisites
import SQLean.ClosedAlter.Checker
import SQLean.CopyContract.FieldSpec

/-! Missing COPY sources in a complete relation-name projection. The
proof forgets access rights, endpoint privileges and execution order.
Each one of those may independently prevent the transfer. -/
namespace SQLean.CopyContract.TargetLookup
open Advanced SelectContract Required
open Lean (Json toJson)

structure Missing (source : String) (P : Catalog → Prop) where
  name : Name
  schema : Option Name
  lookup : ClosedAlter.Lookup source name
  requires : ∀ ts, P ts → Binds name schema ts

def Missing.lift {P Q : Catalog → Prop} (r : Missing source P)
    (implies : ∀ ts, Q ts → P ts) : Missing source Q :=
  ⟨r.name,r.schema,r.lookup,fun ts h => r.requires ts (implies ts h)⟩

private def miss? (source : String) (n : Name) (ns : Option Name) {P : Catalog → Prop}
    (need : ∀ ts, P ts → Binds n ns ts) : Option (Missing source P) := do
  return ⟨n,ns,← ClosedAlter.lookup? source ns n,need⟩

/- Follow only certified edges. Empty fuel or any other unsupported
edge leaves the original catalog obligation in force. -/
mutual
  def from? (source : String) :
      Nat → (f : Option Advanced.From) → Option (Missing source (Source f))
    | _+1, some (.table n _ _ ns) => miss? source n ns (fun _ h => table h)
    | _+1, some (.decorated (.table n _ _ ns) (.inheritance _) []) =>
      miss? source n ns (fun _ h => inherited h)
    | fuel+1, some (.derived q ..) => do
      return (← read? source fuel q).lift (fun _ h => derived h)
    | fuel+1, some (.derivedAnonymous q ..) => do
      return (← read? source fuel q).lift (fun _ h => anonymous h)
    | fuel+1, some (.join .cross l r .comma) => do
      return (← from? source fuel (some (.join .cross l r .none))).lift (fun _ h => commaProduct h)
    | fuel+1, some (.join .cross l r .none) => do
      if ok : independentSide r then
        if let some left := from? source fuel (some l) then
          return left.lift (fun _ h => (crossed ok h).1)
        return (← from? source fuel (some r)).lift (fun _ h => (crossed ok h).2)
      if ok : functionSide r then
        return (← from? source fuel (some l)).lift (fun _ h => functionLeft ok h)
      none
    | fuel+1, some (.join _ l r cond) => do
      if hf : cond ≠ .none ∧ cond ≠ .comma then
        if let some left := from? source fuel (some l) then
          return left.lift (fun _ h => (joined hf.1 hf.2 h).1)
        return (← from? source fuel (some r)).lift (fun _ h => (joined hf.1 hf.2 h).2)
      none
    | _, _ => none

  def read? (source : String) :
      Nat → (q : Advanced.Query) → Option (Missing source (Read q))
    | fuel+1, ⟨.select s,[],false,_,_,_,_,_⟩ => do
      return (← from? source fuel s.source).lift (fun _ h => Required.select h)
    | fuel+1, ⟨.set _ _ l r,[],false,_,_,_,_,_⟩ => do
      if let some left := read? source fuel l then
        return left.lift (fun _ h => (Required.set h).1)
      return (← read? source fuel r).lift (fun _ h => (Required.set h).2)
    | _, _ => none
end

private def subject? (source : String) (fuel : Nat) :
    (subj : CopySubject) → Option (Missing source (Subject subj))
  | .relation id _ => do
    guard id.database.isNone
    miss? source id.name id.schema (fun _ h => relation h)
  | .mutation tree =>
    match path : writeName tree with
    | none => none
    | some (n,ns) => miss? source n ns (fun _ h => written path h)
  | .statement (.query q) => do
    return (← read? source fuel q).lift (fun _ h => statement h)
  | .statement (.insert i) => miss? source i.table i.schema (fun _ h => writes h)
  | .statement (.update u) => miss? source u.table u.schema (fun _ h => writes h)
  | .statement (.delete d) => miss? source d.table d.schema (fun _ h => writes h)
  | _ => none

def Covers (snapshot ts : Catalog) (ns : Option Name) : Prop :=
  ∀ t ∈ ts, (match ns with
    | none => t.exposeUnqualified
    | some s => t.schema == some s) = true →
    ClosedAlter.Represented snapshot InitialCatalog.relationNames t.name

theorem noBinding {name : Name} (lookup : ClosedAlter.Lookup source name)
    (covered : Covers lookup.tables ts ns) (binding : Binds name ns ts) : False := by
  obtain ⟨t,mem,hit⟩ := binding
  obtain ⟨named,accessible⟩ := Bool.and_eq_true_iff.mp hit
  have eq : t.name = name := eq_of_beq named
  exact lookup.absent.excludes (eq ▸ covered t mem accessible)

/-- A missing write target also excludes the descriptor-aware extension,
even if all COPY privileges and every named row descriptor are supplied. -/
theorem noField {cmd : CopyCommand} (lookup : ClosedAlter.Lookup source n) (covered : Covers lookup.tables ts ns)
    (subject : Field.written? cmd.subject = some tree) (path : writeName tree = some (n,ns)) :
    ¬ Nonempty (Field.Certificate p ts rows s cmd) := by
  rintro ⟨c⟩
  have eq := Option.some.inj (c.subject.symm.trans subject)
  exact noBinding lookup covered (c.requires (eq.symm ▸ path))

structure Refutation (source : String) (cmd : CopyCommand) where
  miss : Missing source (Subject cmd.subject)
  direct : ∀ p state, ¬ Nonempty (Certificate p miss.lookup.tables state cmd)
  projected : ∀ p ts state, Covers miss.lookup.tables ts miss.schema →
    ¬ Nonempty (Certificate p ts state cmd)

theorem noTransfer {cmd : CopyCommand} (miss : Missing source (Subject cmd.subject))
    (covered : Covers miss.lookup.tables ts miss.schema) : ¬ Nonempty (Certificate p ts state cmd) := by
  rintro ⟨c⟩
  exact noBinding miss.lookup covered (miss.requires ts ⟨_,_,_,_,_,_,c.transfer⟩)

def exclude? (source : String) (cmd : CopyCommand) (fuel : Nat) :
    Option (Refutation source cmd) := do
  let miss ← subject? source fuel cmd.subject
  return ⟨miss,fun _ _ => noTransfer miss (fun t mem _ => .inr ⟨t,mem,.inl rfl⟩),
    fun _ _ _ covered => noTransfer miss covered⟩

def conditions := [
  "The supplied tables, named key indexes and PostgreSQL 16.15 stock names cover every relation on the effective path or in the requested schema, including temporary tables, views, sequences, partitions and foreign tables.",
  "Name resolution is stable with no intervening hooks or DDL. A missing source precludes the transfer. Endpoint rights, namespace access, options or other checks may fail earlier.",
  "File and program access, transfer data, triggers and execution-time constraints remain external."]

def Refutation.json {source cmd} (r : Refutation source cmd) (inspection : Inspection source cmd) : Json :=
  let fields : List (String × Json) := [
    ("status",toJson "invalid"),("resolution",toJson "closed-tables"),
    ("missingRelation",toJson (r.miss.schema.toList ++ [r.miss.name])),
    ("obstruction",toJson "copy.missing_relation"),("obligations",Json.arr #[]),
    ("conditions",toJson conditions)]
  fields.foldl (fun o pair => o.setObjVal! pair.1 pair.2) inspection.json

end SQLean.CopyContract.TargetLookup
