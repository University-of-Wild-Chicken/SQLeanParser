import SQLean.InitialCatalog.HostLocales
import SQLean.IndexContract.Lookup

/-! Conditional collation bindings for compact inventories. A standalone
declaration starts with no application collations. A query can instead
require a specified visible collation, including its determinism. -/
namespace SQLean.CollationDefinitionContract.Bindings
open Advanced
open Lean (Json toJson)

def profileName := "sqlean-pg16-select-collation-bindings-v0.1"

def createConditions := [
  "PostgreSQL 16.15 UTF8 database postgres, bootstrap superuser sqlean_test, implicit pg_catalog before public. The specified ordinary target schema exists, with no user collations, event triggers or concurrent changes.",
  "The relevant stock collations and host provider facts follow the pinned PostgreSQL 16.15 profile, including ICU locale canonicalization and load errors, libc locales and library versions. A fresh collation identity is available.",
  "This is a standalone registration. The projected result omits physical OIDs and dependencies. IF NOT EXISTS still checks the options and source."]

def selectConditions := [
  "PostgreSQL 16.15 UTF8 with stock types, operators and functions. Implicit pg_catalog precedes public, with exactly the listed compatible visible bindings at the indicated names and no shadowing.",
  "The application ICU collations listed in the report are installed with the indicated determinism. The pg_catalog names en_US, sv_SE and tr_TR, when required, use the corresponding UTF8 libc locales.",
  "This covers query analysis, including the output collations. Comparison, pattern matching, formatting and array contents at execution are external."]

private def stockRows : List Row :=
  let libc := fun n => Locale.mk "c" true none (some n) (some n) none none none
  [⟨100,"pg_catalog","default","sqlean_test",⟨"d",true,none,none,none,none,none,none⟩⟩,
   ⟨950,"pg_catalog","C","sqlean_test",libc "C"⟩,
   ⟨951,"pg_catalog","POSIX","sqlean_test",libc "POSIX"⟩]

private def initial? (cmd : CreateCollation) : Option State := do
  let (ns,n) ← match cmd.name with
    | [n] => some ("public",n)
    | [ns,n] => some (ns,n)
    | _ => none
  guard (TableNamespace.idOK ns && !ns.startsWith "pg_" && ns != "information_schema" &&
    TableNamespace.idOK n && !InitialCatalog.collationNames.contains n)
  let s := InitialCatalog.HostLocales.state n
  let spaces := (ns :: s.names.schemas).eraseDups
  let rows := stockRows ++ s.rows
  let mut keys := n :: rows.map (·.name)
  -- A sole FROM option also invokes source lookup. Keep unknown schemas
  -- open in both spellings, before the projected Names can report 3F000.
  let source := match cmd.source with
    | .copy path => some path
    | .options [o] => if o.name == "from" then (BaseTypeContract.qnames o).toOption else none
    | _ => none
  if let some path := source then
    let src ← match path with
      | [src] | ["pg_catalog",src] | ["public",src] => some src
      | _ => none
    guard (TableNamespace.idOK src && (keys.contains src || !InitialCatalog.collationNames.contains src))
    keys := src :: keys
  return {s with
    names := {s.names with schemas := spaces, usable := spaces, writable := [ns,"public"].eraseDups},
    rows := rows, closedNames := keys.eraseDups}

/-- Each positive result certifies the original transition and one new
catalog row. Failure excludes a certificate for this input. -/
inductive Creation (s : State) (cmd : CreateCollation) where
  | inserted (cert : Certificate (some s) cmd) (row : Row)
      (added : cert.after.rows = s.rows ++ [row]) (allocated : s.fresh = row.oid :: cert.after.fresh)
  | rejected (code : String) (failure : apply s cmd = .error (.sql code))
      (excluded : Certificate (some s) cmd → False)

structure CreateReport (source : String) (cmd : CreateCollation) where
  compact : IndexContract.Lookup.compact source = true
  empty : Advanced.decodeCatalogJson source = .ok []
  state : State
  projected : initial? cmd = some state
  legalInput : legal state = true
  result : Creation state cmd

def create? (source : String) (cmd : CreateCollation) : Option (CreateReport source cmd) :=
  if cp : IndexContract.Lookup.compact source then
    match em : Advanced.decodeCatalogJson source, proj : initial? cmd with
    | .ok [], some s =>
      if wf : legal s then
        match step : apply s cmd with
        | .error (.sql code) =>
          some ⟨cp,em,s,proj,wf,.rejected code step (sqlstate_excludes_certificate s cmd code step)⟩
        | .ok out => do
          let some row := out.rows.getLast? | none
          if valid : legal out then
            if added : out.rows = s.rows ++ [row] then
              if fresh : s.fresh = row.oid :: out.fresh then
                let cert : Certificate (some s) cmd := ⟨s,rfl,wf,out,step,valid⟩
                return ⟨cp,em,s,proj,wf,.inserted cert row added fresh⟩
          none
        | _ => none
      else none
    | _,_ => none
  else none

def CreateReport.issue (r : CreateReport source cmd) : Option String :=
  match r.result with
  | .inserted .. => none
  | .rejected code .. => some code

def CreateReport.json (r : CreateReport source cmd) : Json :=
  let row := match r.result with
    | .inserted _ v .. => Json.mkObj [("schema",toJson v.schema),("name",toJson v.name),
        ("owner",toJson v.owner),("locale",toJson v.locale)]
    | .rejected .. => .null
  Json.mkObj [("kind",toJson "collation-registration"),("sqlstate",toJson r.issue),("inserted",row)]

private def application := ["testcoll_ignore_accents","testcoll_backwards","testcoll_lower_first",
  "testcoll_upper_first","testcoll_shifted","testcoll_numeric","testcoll_de_phonebook",
  "case_sensitive","case_insensitive","lt_insensitive","lt_upperfirst"]

private def entry? (n : Name) : Option CollationEntry := do
  if let some row := CollationEnv.builtin.lookup [n] then return row
  let app := application.contains n
  guard (app || ["sv_SE","tr_TR"].contains n || InitialCatalog.collationNames.contains n)
  let ns := if app then "public" else "pg_catalog"
  let encoding := if app || n == "unicode" || n.endsWith "-x-icu" then none else some "UTF8"
  return ⟨.custom (ns ++ "." ++ n),ns,n,encoding,!["case_insensitive","lt_insensitive"].contains n,true⟩

private def arg? : Advanced.Expr → Option (List CollationEntry)
  | .literal (.text _) | .null | .cast (.literal (.text _)) _ => some []
  | .collate (.literal (.text _)) [n] | .collate (.cast (.literal (.text _)) _) [n] =>
    (entry? n).map List.singleton
  | _ => none

private def mentions? : Advanced.Expr → Option (List CollationEntry)
  | .binary _ l r | .pattern l r _ | .regex l r _ _ => do return (← arg? l) ++ (← arg? r)
  | .call ["string_to_array"] args | .call ["to_char"] args => do return (← args.mapM arg?).flatten
  | _ => none

private def bindings? (q : Advanced.Query) : Option (List CollationEntry) := do
  guard (q.ctes.isEmpty && !q.recursive && q.locking.isEmpty && q.orderBy.isEmpty &&
    q.offset.isNone && q.limit.isNone)
  let .select s := q.body | none
  guard (s.source.isNone && s.whereClause.isNone && s.groupBy.isEmpty && s.having.isNone &&
    !s.distinct && s.distinctOn.isEmpty)
  let mut rows := []
  for item in s.items do
    let .expression e alias := item | none
    guard (alias.all TableNamespace.idOK)
    rows := rows ++ (← mentions? e)
  let extra := rows.eraseDups.filter (fun r => (CollationEnv.builtin.lookup [r.name]).isNone)
  guard (!extra.isEmpty)
  return extra

private def profile (rows : List CollationEntry) :=
  SelectContract.Profile.basicV37.withCollations {entries := CollationEnv.builtin.entries ++ rows}

structure SelectReport (source : String) (q : Advanced.Query) where
  compact : IndexContract.Lookup.compact source = true
  empty : Advanced.decodeCatalogJson source = .ok []
  rows : List CollationEntry
  bound : bindings? q = some rows
  columns : List SelectContract.OutputColumn
  valid : SelectContract.SelectValid (profile rows) [] [] q columns

def select? (source : String) (q : Advanced.Query) : Option (SelectReport source q) :=
  if cp : IndexContract.Lookup.compact source then
    match em : Advanced.decodeCatalogJson source, binds : bindings? q with
    | .ok [], some rows => do
      let cert ← (SelectContract.checkQuery (profile rows) [] [] q).toOption
      return ⟨cp,em,rows,binds,cert.output,cert.valid⟩
    | _,_ => none
  else none

def SelectReport.json (r : SelectReport source q) : Json :=
  let entries := r.rows.map fun e => Json.mkObj [("schema",toJson e.schema),("name",toJson e.name),
    ("encoding",toJson e.encoding),("deterministic",toJson e.deterministic),("identity",toJson e.id.label)]
  Json.mkObj [("kind",toJson "visible-collations"),("entries",toJson entries)]

end SQLean.CollationDefinitionContract.Bindings
