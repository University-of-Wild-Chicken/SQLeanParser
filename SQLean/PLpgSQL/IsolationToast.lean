import SQLean.InitialCatalog.Creation
import SQLean.PostgresScript.PLDefinition
import SQLean.PLpgSQL.Checker

/-!
A conditional entry for SELECT INTO a named composite before COMMIT.
Use the ordinary PL compiler on the stored DO block with the supplied
composite. Check the commands through PERFORM with the table and the
two stock advisory-lock overloads. The final expression reads the entire
named datum via record_out, even after the original row has disappeared.
-/
namespace SQLean.PLpgSQL.IsolationToast
open Advanced SelectContract PostgresScript.PLDefinition
open Lean (Json toJson)

structure Site where
  relation : Name
  composite : Name
  localName : Name
  lockPath : List Name
  key : Nat
  message : String
  lengthPath : List Name

def Site.program (s : Site) (tail : PLProgram) : PLProgram :=
  let q : Advanced.Query := {body := .select {items := [.all none none],source := some (.table s.relation)}}
  .declared [.scalar {name := s.localName, type := ⟨.named none s.composite,[]⟩}]
    (.intoRows q false [s.localName]
      (.mutation (.delete {table := s.relation}) none
        (.transaction true none (.perform (.call s.lockPath [.literal (.int s.key)]) tail)))) .done

def Site.notice (s : Site) : PLProgram :=
  let text := Advanced.Expr.cast (.column none s.localName none) ⟨.text,[]⟩
  .raiseMessage .notice s.message [.call s.lengthPath [text]] .done

def descriptor (name : Name) (k : Advanced.TypeName) : CatalogTable :=
  {name, schema := some "public", columns := [
    {name := "a",type := ⟨k,[]⟩},{name := "b",type := ⟨.text,[]⟩}]}

def Site.catalog (s : Site) : Catalog := [descriptor s.relation .int]

/-- Only signatures enter CallContract's overload search. Both pg_proc
rows are visible. An int4 literal on its own selects the int8 overload. -/
def lockRegistry : CallContract.Registry := {
  searchPath := ["pg_catalog","public"]
  definitions := [[Advanced.TypeName.bigInt],[.int,.int]].map fun ins =>
    {schema := some "pg_catalog", name := "pg_advisory_lock", result := .voidFunction,
     body := .quoted [], arguments := ins.map fun arg => {name := none,type := ⟨arg,[]⟩}}}

def Site.caller (s : Site) : Caller :=
  {compositeTypes := [descriptor s.composite .bigInt],registry := some lockRegistry}

def rowFields (first : ScalarType) : List OutputColumn :=
  [⟨"a",⟨first,true⟩,none⟩,⟨"b",⟨.text,true⟩,some .databaseDefault⟩]

/-- OIDs for the new named row types and arrays are symbolic. The
standalone composite is visible to type lookup only. -/
def Site.installed? (s : Site) : Option LanguageRoutineContract.State := do
  let initial ← InitialCatalog.initialRoutineState []
  let rows : List LanguageRoutineContract.TypeBinding :=
    [⟨32768,"public",s.composite,true,true,some 32769,some true⟩,
     ⟨32770,"public",s.relation,true,true,some 32771,some true⟩]
  return {initial with
    types := initial.types ++ rows
    visibleRelations := some (("public",s.relation) :: initial.visibleRelations.getD [])}

private def fresh (n : Name) :=
  TableNamespace.idOK n && InitialCatalog.hasType? none n == some false &&
    !InitialCatalog.relationNames.contains n && !n.startsWith "_"

def site? (b : PLProgram) : Option Site := do
  let .declared [.scalar ⟨v,⟨.named none t,[]⟩,_,_,_⟩]
    (.intoRows _ _ _ (.mutation (.delete d) _
      (.transaction _ _ (.perform (.call lock [.literal (.int k)])
        (.raiseMessage _ msg [.call fn _] _))))) _ := b | none
  let s : Site := ⟨d.table,t,v,lock,k,msg,fn⟩
  guard (fresh s.relation && fresh t && s.relation != t && TableNamespace.idOK v &&
    !["found","sqlstate","sqlerrm",t,s.relation].contains v && k ≤ 2147483647 &&
    builtinName lock == some "pg_advisory_lock" && builtinName fn == some "length")
  guard (b == s.program s.notice)
  return s

/-- SELECT INTO copies by live position. Integer widening and the text
copy preserve the logical values. This model assumes stock detoasting of
the PL datum and makes no claim about the storage engine or scheduling.
Restrict the length formula to nonempty, unquoted ASCII word payloads. -/
structure Input where
  number : Int
  int4 : -2147483648 ≤ number ∧ number ≤ 2147483647
  payload : String
  nonempty : payload ≠ ""
  plain : payload.toList.all Char.isAlphanum = true
  bounded : payload.length ≤ 1073741780

structure Frame where
  heap : List Input
  datum : Option Input

def Frame.assign (f : Frame) : Frame := {f with datum := f.heap.head?}
def Frame.delete (f : Frame) : Frame := {f with heap := []}

def Frame.finish (f : Frame) (atomic : Bool) : Except String Frame :=
  if atomic then .error "2D000" else .ok f

def Input.recordText (r : Input) := "(" ++ toString r.number ++ "," ++ r.payload ++ ")"

def Frame.read (f : Frame) : Option Nat := f.datum.map (·.recordText.length)

theorem atomic_rejected (f : Frame) : f.assign.delete.finish true = .error "2D000" := rfl

/-- After deletion and a non-atomic commit the read depends only on the
assigned datum, for any heap the next transaction observes. -/
theorem survives (r : Input) (next : List Input) :
    let f : Frame := ⟨[r],none⟩
    f.assign.delete.finish false = .ok ⟨[],some r⟩ ∧
    ({f.assign.delete with heap := next} : Frame).read =
      some ((toString r.number).length + r.payload.length + 3) := by
  refine ⟨rfl,?_⟩
  simp [Frame.read,Frame.assign,Frame.delete,Input.recordText]
  have h₁ : "(".length = 1 := rfl
  have h₂ : ",".length = 1 := rfl
  have h₃ : ")".length = 1 := rfl
  omega

structure Certificate (source : String) (b : PLProgram) where
  site : Site
  analyzed : site? b = some site
  shape : (b == site.program site.notice) = true
  stored : String
  extracted : inlinePLSource? source = some stored
  state : LanguageRoutineContract.State
  supplied : site.installed? = some state
  access : LanguageRoutineContract.InlineAccess (some state)
  compiled : CompiledBlock stored b (inlineContext (some state))
  commands : PLpgSQL.Certificate .basicV37 (site.program .done) site.catalog site.caller
  input : tableRow? site.catalog none site.relation = some (rowFields .int32)
  output : (site.caller.anonymous site.catalog).compositeRow? none site.composite = some (rowFields .int64)
  format : formatSlots site.message.toList = 1
  length : resolveOverload (functionCatalog "length") [.known ⟨.text,true⟩] =
    some ⟨[.text],.int32⟩

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def check? (source : String) (b : PLProgram) : Option (Certificate source b) := do
  match analyzed : site? b, text : inlinePLSource? source with
  | some s, some stored =>
    let .ok (.doBlock actual) := Advanced.parse source | none
    guard (actual == b)
    match state : s.installed? with
    | some installed =>
      let ⟨shape⟩ ← requireProof ((b == s.program s.notice) = true)
      let ⟨access⟩ ← (LanguageRoutineContract.checkPLAccess (some installed)).toOption
      let compiled ← (checkBlock stored b (inlineContext (some installed))).toOption
      let ⟨commands⟩ ← (PLpgSQL.check .basicV37 1024 (s.program .done) s.catalog s.caller).toOption
      let ⟨input⟩ ← requireProof (tableRow? s.catalog none s.relation = some (rowFields .int32))
      let ⟨output⟩ ← requireProof ((s.caller.anonymous s.catalog).compositeRow? none s.composite =
        some (rowFields .int64))
      let ⟨format⟩ ← requireProof (formatSlots s.message.toList = 1)
      let ⟨length⟩ ← requireProof (resolveOverload (functionCatalog "length") [.known ⟨.text,true⟩] =
        some ⟨[.text],.int32⟩)
      return ⟨s,analyzed,shape,stored,text,installed,state,access,compiled,commands,input,output,format,length⟩
    | none => none
  | _,_ => none

variable {source : String} {b : PLProgram}

def Certificate.issue (_ : Certificate source b) : Option Diagnostic := none

def Certificate.conditions (_ : Certificate source b) := [
  "Separate installed environment on PostgreSQL 16.15 with the indicated public table and standalone composite, stock PL/pgSQL, default search path and bootstrap privileges. No triggers, rules, dropped fields or concurrent DDL.",
  "Top-level DO outside a transaction block. The table contains one row with non-null int4 and nonempty alphanumeric text of at most 1073741780 characters. The local datum owns its text after assignment.",
  "The advisory lock is eventually granted. Waiting, resource limits, physical TOAST storage, VACUUM timing and other session effects remain external."]

def Certificate.report (c : Certificate source b) : Json :=
  let s := c.site
  let descriptorJson := fun (name : Name) (oids : List Nat) =>
    Json.mkObj [("schema","public"),("name",toJson name),("columns",toJson ["a","b"]),("types",toJson oids)]
  Json.mkObj [("stage","plpgsql-conditional-entry"),("compiled",toJson true),
    ("table",descriptorJson s.relation [23,25]),("composite",descriptorJson s.composite [20,25]),
    ("variable",toJson s.localName),("assignment","positional"),("wideningOid",toJson 481),
    ("deleteAll",toJson true),("nonAtomic",toJson true),("commit",toJson true),
    ("advisoryLock",Json.mkObj [("oid",toJson 2880),("key",toJson s.key)]),
    ("notice",Json.mkObj [("format",toJson s.message),("recordOut",toJson 2291),
      ("textIn",toJson 46),("length",toJson 1317),("resultOid",toJson 23),
      ("characters","decimalLength(a) + length(b) + 3")])]

end SQLean.PLpgSQL.IsolationToast
