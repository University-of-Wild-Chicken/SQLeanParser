import SQLean.ForeignTableContract.Prerequisites
import SQLean.ForeignTableContract.Json
import SQLean.IndexContract.Lookup

/-! Parent-free foreign tables. The column descriptor and option order
are fixed before lookup. The server's wrapper can still reject the options. -/
namespace SQLean.ForeignTableContract.Creation
open Advanced
open Lean (Json toJson)

abbrev Field := ForeignField DataType

/-- A missing privilege or an unmodeled validator can block installation,
but changing those facts cannot change a projected column. -/
theorem resolveColumns {fs : List Field} {cs : List Column}
    (projected : fs.mapM localColumn = some cs) (s : State) (w : ForeignContract.Wrapper) :
    fs.mapM (declared s w) = if cs.all (usableColumn s w) then some cs else none := by
  induction fs generalizing cs with
  | nil =>
    simp at projected
    subst cs
    rfl
  | cons f fs ih =>
    cases h : localColumn f with
    | none => simp [List.mapM_cons,h] at projected
    | some c =>
      cases hs : fs.mapM localColumn with
      | none => simp [List.mapM_cons,h,hs] at projected
      | some tail =>
        have eq : c :: tail = cs := by simpa [List.mapM_cons,h,hs] using projected
        subst cs
        rw [List.mapM_cons,ih hs]
        cases allowed : usableColumn s w c <;> cases rest : tail.all (usableColumn s w) <;>
          simp only [declared,h,Option.bind_eq_bind,Option.bind_some,allowed,List.all_cons,rest] <;> rfl

def standalone (ns : Option Name) (n : Name) (fs : List Field) (server : Name) (opts : Options) :
    ForeignTableDefinition :=
  ⟨⟨ns.toList ++ [n],[]⟩,false,fs.map .field,.ordinary [],server,opts⟩

def namesOK (ns : Option Name) (n server : Name) : Bool :=
  DDLContract.exactName n && n.utf8ByteSize ≤ 62 && ForeignContract.idOK server &&
    ns.all (fun s => DDLContract.exactName s && !s.startsWith "pg_" && s != "information_schema")

structure Plan (cmd : Cmd) where
  ns : Option Name
  name : Name
  fields : List Field
  server : Name
  options : Options
  source : cmd = .create ns name false fields server options
  exactNames : namesOK ns name server = true
  tableOptions : ForeignContract.optionsOK options = true
  columns : List Column
  projected : fields.mapM localColumn = some columns
  legalLayout : columnsOK columns = true
  precise : columns.all (fun c => DDLContract.exactName c.name) = true
  columnOptions : columns.all (fun c => ForeignContract.optionsOK c.options) = true

def Plan.row (p : Plan cmd) (dest actor : Name) : Table :=
  ⟨dest,p.name,actor,p.server,p.columns,p.options⟩

/-- Binding obligations are independent of any proposed successor. -/
structure Binding (p : Plan cmd) (f : ForeignContract.State) (s : State) where
  dest : Name
  target : locate s ⟨p.ns.toList ++ [p.name],[]⟩ true = .ok (dest,p.name)
  space : fresh s dest p.name = true
  server : ForeignContract.Server
  lookup : serverFor f p.server = some server
  usage : serverUsage f server = true
  wrapper : ForeignContract.Wrapper
  found : wrapperFor f server = some wrapper
  options : optionsValid s wrapper false p.options = true
  columns : p.columns.all (usableColumn s wrapper) = true

private theorem plainFields (fs : List Field) :
    asSimpleFields (fs.map .field) = .ok fs ∧
    (fs.map ForeignTableElement.field).any forbiddenElement = false ∧
    (fs.map ForeignTableElement.field).findSome? ConstraintActions.foreignElement = none := by
  induction fs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons f fs ih =>
    unfold asSimpleFields at *
    simp [List.mapM_cons,ih.1,forbiddenElement,ih.2.1,List.findSome?,
      ConstraintActions.foreignElement,ih.2.2]
    rfl

theorem Plan.defines (p : Plan cmd) (b : Binding p f s) :
    define f s (standalone p.ns p.name p.fields p.server p.options) =
      .ok (installed s (p.row b.dest f.actor)) := by
  obtain ⟨simple,permitted,syntaxOK⟩ := plainFields p.fields
  have cols := resolveColumns p.projected s b.wrapper
  rw [ite_eq_left b.columns] at cols
  have layout := p.legalLayout
  simp only [columnsOK,Bool.and_eq_true,decide_eq_true_eq] at layout
  have room := b.space
  simp only [fresh,Bool.and_eq_true,Bool.not_eq_true'] at room
  have allowed : s.names.createSchemas.contains b.dest = true := room.1.1.1.1.1.1.1
  have empty : s.names.relations.contains (b.dest,p.name) = false := room.1.1.2
  have validNames : p.columns.all (fun c => DDLContract.userColumn c.name) = true := by
    simp only [List.all_eq_true,Bool.and_eq_true] at layout ⊢
    exact fun c mem => (layout.2 c mem).1
  simp only [define,standalone,checkWrittenSyntax,syntaxOK,requireDefinition,withinDefinition,
    b.target,allowed,empty,b.space,permitted,bareOverride,simple,b.lookup,b.usage,b.found,
    b.options,cols,p.precise,layout.1.1,layout.1.2,validNames,p.legalLayout,Plan.row,
    Bind.bind,Except.bind,pure,Except.pure,List.isEmpty,List.all_nil,Bool.not_true,
    Bool.false_eq_true, Bool.true_and,ite_true,ite_false,Option.isSome,decide_eq_true]

/-- In any binding meeting the stated conditions the concrete judgment
has exactly the projected successor, including the new row and array types. -/
theorem Plan.transition_iff (p : Plan cmd) (b : Binding p f s) :
    Transition f s cmd after ↔ after = installed s (p.row b.dest f.actor) := by
  have source : writtenDefinition cmd = some (standalone p.ns p.name p.fields p.server p.options) := by
    exact congrArg writtenDefinition p.source
  constructor
  · intro t
    cases t with
    | definition src checked =>
      cases Option.some.inj (src.symm.trans source)
      exact Except.ok.inj (checked.symm.trans (p.defines b))
    | importSchema => contradiction
  · rintro rfl
    exact .definition source (p.defines b)

structure Checked (env : String) (cmd : Cmd) where
  input : Inspection env cmd
  compact : IndexContract.Lookup.compact env = true
  empty : decodeCatalogJson env = .ok []
  plan : Plan cmd

/-- PostgreSQL stores options as key=value. Only refute option names
that fit in an identifier. Truncation can discard an equals sign. -/
def malformed (opts : Options) :=
  opts.any (fun o => ForeignContract.idOK o.1 && o.1.toList.contains '=')

private theorem encoded {opts : Options} (ok : ForeignContract.optionsOK opts = true) :
    malformed opts = false := by
  simp only [ForeignContract.optionsOK,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ok
  simp only [malformed,List.any_eq_false]
  intro o mem
  rw [(ok.2 o mem).1.2,Bool.and_false]
  decide

def badKey : Cmd → Bool
  | .create _ _ false fs _ opts => malformed opts || fs.any (fun f => malformed f.options)
  | _ => false

structure Rejected (env : String) (cmd : Cmd) where
  input : Inspection env cmd
  compact : IndexContract.Lookup.compact env = true
  empty : decodeCatalogJson env = .ok []
  key : badKey cmd = true
  excludes : ∀ {f s after}, ¬ Transition f s cmd after

def reject? (i : Inspection env cmd) : Option (Rejected env cmd) := do
  if compact : IndexContract.Lookup.compact env then
    match empty : decodeCatalogJson env with
    | .ok [] =>
      if key : badKey cmd then
        return ⟨i,compact,empty,key,by
          intro f s after step
          cases cmd with
          | create ns n g fields server opts =>
            cases g with
            | true => contradiction
            | false =>
              cases step with
              | definition src h =>
                have eq := Option.some.inj src
                subst_vars
                obtain ⟨table,cols⟩ := options_of_definition h rfl rfl (plainFields fields).1
                change ForeignContract.optionsOK opts = true at table
                have clean : fields.any (fun f => malformed f.options) = false := by
                  simp only [List.any_eq_false]
                  intro f mem
                  rw [encoded (cols f mem)]
                  decide
                simp [badKey,encoded table,clean] at key
          | define | importSchema => contradiction⟩
      none
    | _ => none
  else none

def Rejected.json (r : Rejected env cmd) : Json :=
  (r.input.json.setObjVal! "status" "invalid").setObjVal! "resolution" "option-key"

def check? (i : Inspection env cmd) : Option (Checked env cmd) := do
  if compact : IndexContract.Lookup.compact env then
    match empty : decodeCatalogJson env with
    | .ok [] =>
      match source : cmd with
      | .create ns n false fs server opts =>
        if names : namesOK ns n server then
          if options : ForeignContract.optionsOK opts then
            match projected : fs.mapM localColumn with
            | some cs =>
              if layout : columnsOK cs then
                if precise : cs.all (fun c => DDLContract.exactName c.name) then
                  if legal : cs.all (fun c => ForeignContract.optionsOK c.options) then
                    return ⟨i,compact,empty,⟨ns,n,fs,server,opts,source,names,options,
                      cs,projected,layout,precise,legal⟩⟩
              none
            | none => none
        none
      | _ => none
    | _ => none
  else none

def conditions := [
  "PostgreSQL 16.15 with an ordinary writable target namespace and CREATE. The relation, row type and implicit array names must be vacant. The current role owns the new table.",
  "Supply legal foreignState and foreignTableState inventories with USAGE on the server and listed stock types. Require unshadowed type and collation bindings and a legal output inventory.",
  "The wrapper has no validator or uses the registered postgres_fdw validator with only supported options. No hooks, concurrent DDL, remote access or execution is certified."]

/-- The original statement owns the option values. Reference them by index
instead of echoing potentially sensitive strings in the assurance report. -/
private def optionRefs (xs : Options) : Json :=
  toJson (xs.zipIdx.map fun ((k,_),i) => Json.mkObj [("name",toJson k),("valueFrom",toJson i)])

def Checked.json (c : Checked env cmd) : Json :=
  let p := c.plan
  let cols := p.columns.map fun col => (toJson col).setObjVal! "options" (optionRefs col.options)
  let effect := Json.mkObj [
    ("kind","createForeignTable"),("owner","current-user"),("arrayName",toJson ("_" ++ p.name)),
    ("columns",toJson cols),("builtinUsage",toJson ((p.columns.map (·.type.name)).eraseDups)),
    ("options",optionRefs p.options),
    ("postgresFdwOptions",toJson (stockOptions false p.options && p.columns.all (fun x => stockOptions true x.options)))]
  [("status",toJson "valid"),("resolution",toJson "conditional-creation"),
    ("effect",effect),("conditions",toJson conditions)].foldl
    (fun j field => j.setObjVal! field.1 field.2) c.input.json

end SQLean.ForeignTableContract.Creation
