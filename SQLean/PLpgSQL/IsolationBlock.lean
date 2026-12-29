import SQLean.DDLContract.TableStorage
import SQLean.InitialCatalog.Creation
import SQLean.InitialCatalog.Spec
import SQLean.PostgresScript.PLDefinition
import SQLean.PLpgSQL.Spec

/-! Local exception paths in a fresh database. A missing object may
prevent any catalog change while still allowing DO to complete. Check the
stored source independently, including an unreachable utility command. -/
namespace SQLean.PLpgSQL.IsolationBlock
open Advanced PostgresScript.PLDefinition
open Lean (Json toJson)

def conditions :=
  ["Stock PostgreSQL 16.15 PL/pgSQL and pg_catalog, bootstrap superuser, default search path and string parsing, empty public schema, no temporary objects. Only pg_default and pg_global exist. No concurrent DDL, event triggers, interruptions or resource failures. The contract records the handler path, not client message delivery."]

private def missingSpace (name : Name) :=
  TableNamespace.idOK name && !(InitialCatalog.storage false).tablespaces.contains name

private def skipped? (q : Advanced.Query) (cmd : TablespaceDDL) : Bool := Id.run do
  let .rename dest := cmd.edit | return false
  let filter := Advanced.Expr.binary .eq (.column none "spcname" none) (.literal (.text cmd.name))
  let .select s := q.body | return false
  let some (.table "pg_tablespace" none [] schema) := s.source | return false
  return schema.all (· == "pg_catalog") && missingSpace cmd.name && TableNamespace.idOK dest &&
    q == {body := .select {items := [], source := s.source, whereClause := some filter}}

private def warning? (msg : String) (arg : Advanced.Expr) : Bool := Id.run do
  let .call path [.column none "sqlerrm" none,.literal (.text "[0-9]+"),.literal (.text replacement)] :=
    arg | return false
  return (path == ["regexp_replace"] || path == ["pg_catalog","regexp_replace"]) &&
    formatSlots msg.toList == 1 && replacement.utf8ByteSize ≤ 63 &&
    replacement.toList.all (fun c => c.isAlphanum || c == '_')

private def revoke? (cmd : ObjectPrivileges) : Option Name := do
  let ⟨.revoke false false,.listed [⟨"select",[]⟩],.objects .table [ref],[.publicRole],none⟩ := cmd | none
  guard (ref.database.isNone && ref.schema.all (· == "public") && TableNamespace.idOK ref.name)
  let some (.rejected "42P01" _ _) := InitialCatalog.analyze (.objectPrivileges cmd) | none
  return ref.name

/-- Only a literal, single, independently parsed CREATE is eligible. The
storage checker must derive missing tablespace, not merely a matching code
from some other operation in the dynamic string. -/
private def dynamic? (sql : String) : Option (Name × Name) := do
  let .ok parsed := PostgresGrammar.parse sql | none
  guard (PostgresGrammar.ReductionErrors.first parsed.lexical.pieces parsed.grammatical.tree).isNone
  let .ok (.createTable c) := Advanced.parse sql | none
  let some space := c.options.tablespace | none
  let [column] := c.columns | none
  guard (missingSpace space && c.schema.all (· == "public") && TableNamespace.idOK c.name &&
    DDLContract.userColumn column.name && column == {name := column.name,type := ⟨.int,[]⟩} &&
    c.constraints.isEmpty && c.options == {tablespace := some space, partitionBy := some ("range",[⟨.column column.name,none,none⟩])})
  let .ok (.refuted "42704" _) := DDLContract.TableStorage.analyze .basicV37 [] []
    (InitialCatalog.tableNamespace false) (InitialCatalog.storage false) c false | none
  return (c.name,space)

inductive Path : PLProgram → Type where
  | skipped {q cmd} (empty : skipped? q cmd = true) :
      Path (.branch (.exists q) (.sqlStatement (.tablespace cmd) .done) .done .done)
  | revoked {cmd msg arg} (rel : Name) (failed : revoke? cmd = some rel) (handler : warning? msg arg = true) :
      Path (.handled [] (.sqlStatement (.privileges cmd) .done)
        (.last [.others] (.raiseMessage .warning msg [arg] .done)) .done)
  | caught {sql msg} (table space : Name) (failed : dynamic? sql = some (table,space))
      (handler : formatSlots msg.toList = 0) :
      Path (.handled [] (.executeSQL (.runtime (.literal (.text sql))) [] .discard .done)
        (.last [.named "undefined_object"] (.raiseMessage .notice msg [] .done)) .done)

def path? : (b : PLProgram) → Option (Path b)
  | .branch (.exists q) (.sqlStatement (.tablespace cmd) .done) .done .done =>
    if h : skipped? q cmd = true then some (.skipped h) else none
  | .handled [] (.sqlStatement (.privileges cmd) .done)
      (.last [.others] (.raiseMessage .warning msg [arg] .done)) .done => do
    let ⟨rel,failed⟩ ← (revoke? cmd).attach
    if h : warning? msg arg = true then return .revoked rel failed h else none
  | .handled [] (.executeSQL (.runtime (.literal (.text sql))) [] .discard .done)
      (.last [.named "undefined_object"] (.raiseMessage .notice msg [] .done)) .done => do
    let ⟨(t,s),failed⟩ ← (dynamic? sql).attach
    if h : formatSlots msg.toList = 0 then return .caught t s failed h else none
  | _ => none

def Path.json {b : PLProgram} : Path b → Json
  | .skipped (cmd := cmd) _ => Json.mkObj [
    ("action","skip-rename"),("tablespace",toJson cmd.name),("exists",toJson false),("sourceOid",toJson 1213)]
  | .revoked n _ _ => Json.mkObj [
    ("action","revoke"),("relation",toJson n),("caught","42P01"),("handler","others"),
    ("severity","WARNING"),("functionOid",toJson 2284)]
  | .caught t s _ _ => Json.mkObj [
    ("action","execute-create-table"),("relation",toJson t),("tablespace",toJson s),
    ("caught","42704"),("handler","undefined_object"),("severity","NOTICE")]

structure Certificate (source : String) (block : PLProgram) where
  outer : Advanced.parse source = .ok (.doBlock block)
  path : Path block
  stored : String
  extracted : inlinePLSource? source = some stored
  state : LanguageRoutineContract.State
  stock : InitialCatalog.initialRoutineState [] = some state
  access : LanguageRoutineContract.InlineAccess (some state)
  compiled : CompiledBlock stored block (inlineContext (some state))
  compact : CompiledBlock stored block (inlineContext none)

def check? (source : String) : Option (Σ b : PLProgram, Certificate source b) := do
  match parsed : Advanced.parse source with
  | .ok (.doBlock b) =>
    let path ← path? b
    let ⟨stored,read⟩ ← (inlinePLSource? source).attach
    let ⟨s,stock⟩ ← (InitialCatalog.initialRoutineState []).attach
    let ⟨access⟩ ← (LanguageRoutineContract.checkPLAccess (some s)).toOption
    let compiled ← (checkBlock stored b (inlineContext (some s))).toOption
    let compact ← (checkBlock stored b (inlineContext none)).toOption
    return ⟨b,parsed,path,stored,read,s,stock,access,compiled,compact⟩
  | _ => none

end SQLean.PLpgSQL.IsolationBlock
