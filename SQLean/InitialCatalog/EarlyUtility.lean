import SQLean.PostgresEncoding
import SQLean.InitialCatalog.Spec
import SQLean.SelectContract.MalformedInput

/-! First failing operations in fresh, standalone PostgreSQL utility commands.
Lookup, option decoding and uniqueness checks have different error precedence.
These rules inspect the typed command after raw parsing and before execution. -/
namespace SQLean.InitialCatalog.EarlyUtility
open Advanced SelectContract.MalformedInput

private def idOK := TableNamespace.idOK

private def absentPath : List Name → Option String
  | [ns,n] => do
    guard (idOK ns && idOK n && unknownSchema ns)
    return "3F000"
  | [db,ns,n] => do
    guard (idOK db && db != "postgres" && idOK ns && idOK n)
    return "0A000"
  | _ => none

-- No PostgreSQL 16 option in the option sets below has a numeric
-- suffix following an underscore. Leave all other spellings to the
-- command-specific checkers.
private def unknownOption (n : Name) : Bool :=
  idOK n && malformedInput n

private def fresh (n : Name) := idOK n && !catalogNames.contains n && !relationNames.contains n

private def foreignTableFailure : ForeignTableCommand DataType → Option String
  | .define t => do
    let [n] := t.target.path | none
    guard (fresh n && t.target.indirection.isEmpty && t.options.isEmpty && idOK t.server)
    match t.origin, t.elements with
    | .ordinary [], [.table (.like _ [])] => return "0A000"
    | .partition p (.ordinary .fallback), [.table (.overrideColumn col false [])] =>
      let [parent] := p.path | none
      guard (p.indirection.isEmpty && idOK col && (QueryLookup.relation none parent).isSome)
      return "42P01"
    | _,_ => none
  | _ => none

/-- PostgreSQL 16 DecodeInterval consumes the unsigned trailing field
before the unrecognized word. The smallest explicitly specified unit
defaults to seconds and HOUR TO MINUTE uses minutes. Its time component
must fit signed 64-bit microseconds before the invalid token is reported. -/
def intervalOverflow? (v : String) (leading : Option Nat)
    (fields : Option (ZoneIntervalField × Option ZoneIntervalField)) : Option Bool := do
  guard (leading.all (· ≤ 6) && malformedInput v && unknownTemporalWord v)
  let [_,digits] := v.splitOn "_" | none
  let n ← digits.toNat?
  let seconds ← match fields with
    | none => some 1
    | some (.hour,none) => some 3600
    | some (.minute,none) | some (.hour,some .minute) => some 60
    | _ => none
  return decide (n * seconds * 1000000 > 9223372036854775807)

private def failure? : Statement → Option String
  | .loadLibrary f => do
    guard (malformedInput f)
    return "58P01"
  | .withStatement ⟨true,[b],_⟩ => do
    let .delete r := b.body | none
    -- The recursive CTE walk sees the unqualified target RangeVar
    -- before the actual DELETE target lookup.
    guard (idOK b.name && b.name == r.table && r.schema.isNone &&
      r.alias.isNone && r.usingSource.isNone && r.whereClause.isNone && r.returning.isEmpty)
    return "42P19"
  | .view (.create _ _ _ q) => do
    let .select s := q.body | none
    guard (q == {body := .select {items := s.items}})
    let [.expression (.pgScalar (.operatorCall op _) args) _] := s.items | none
    let [ns] := op.qualifiers | none
    guard (idOK ns && unknownSchema ns && args.all (fun a => a matches .literal (.int _)))
    return "3F000"
  | .refreshCollation r => do
    guard (r.database.all (· == "postgres") && idOK r.name)
    if r.schema.any unknownSchema then return "3F000"
    guard (r.schema.all (· == "pg_catalog") && r.name == "default")
    return "XX000"
  | .view (.drop (some "pg_temp") n false _) => do
    guard (idOK n)
    return "3F000"
  | .roleDDL ⟨_,.declaration true (.named n) [.validUntil v]⟩ => do
    guard (idOK n && !n.startsWith "pg_" && !roleNames.contains n && v.toLower == "localtime")
    return "22007"
  | .guc (.assign .implicit [n] (.values [.text v])) => do
    -- The abbreviation file reader only accepts alphabetic file names.
    guard (n.toLower == "timezone_abbreviations" && v.toList.any (· == '_'))
    return "22023"
  | .baseType c => absentPath c.target
  | .structuredType (.range path [⟨key,none⟩]) => do
    guard (unknownOption key)
    if let [n] := path then
      guard (fresh n)
      return "42601"
    absentPath path
  | .searchDefinition d => do
    let [n] := d.name | none
    let [⟨key,none⟩] := d.options | none
    guard (idOK n && unknownOption key)
    match d.kind with
    | .dictionary => return "42P17"
    | .configuration => return "42601"
    | _ => none
  | .sequenceDDL c => do
    guard (c.create && !c.conditional && c.target.schema.isNone && fresh c.target.name &&
      c.persistence == .permanent)
    let [.cycle _,.cycle _] := c.options | none
    return "42601"
  | .foreignDDL (.wrapper true n [a,b] []) => do
    guard (idOK n && a.function.isNone && b.function.isNone && a.validator == b.validator)
    return "42601"
  | .foreignTable t => foreignTableFailure t
  | .callableDefinition (.aggregate false [n] .legacy opts) => do
    guard (fresh n && !opts.isEmpty && opts.all (fun o =>
      unknownOption o.name && o.value == some .noneKeyword))
    return "42P13"
  | .enumDDL c => do
    let .create labels := c.edit | none
    guard (c.database.isNone && c.schema.isNone && fresh c.name && labels.all idOK && !decide labels.Nodup)
    return "23505"
  | .typeDefinition c => do
    let .createComposite attrs := c.action | none
    -- Duplicate names in the attribute list fail before type lookup,
    -- including for different or unresolved simple field types.
    guard (c.schema.isNone && fresh c.name && attrs.length ≤ 1600 &&
      attrs.all (fun a => idOK a.1 && a.2.modifiers.isEmpty && !a.2.name.isArray) &&
      !decide (attrs.map Prod.fst).Nodup)
    return "42701"
  | .replicationDDL (.subscriptionCreate n conn pubs opts) => do
    guard (idOK n && !pubs.isEmpty && pubs.all idOK)
    match opts with
    | [] =>
      -- A plain word with no equals sign is neither a URI nor a
      -- keyword/value connection string. No publisher is consulted.
      guard (malformedInput conn)
      return "42601"
    | [o] => do guard (unknownOption o.name); return "42601"
    | _ => none
  | .guc (.special _ (.names (some v))) => do
    -- Session and local scope change the lifetime of an accepted
    -- assignment. Both still check the client encoding first.
    -- Reuse the encoding table used by CREATE CONVERSION. Aliases
    -- such as "latin_1" remain valid after punctuation is removed.
    guard (idOK v && v.toList.all (fun c => c.toNat < 128) &&
      (PostgresEncoding.resolve v).isNone)
    return "22023"
  | .guc (.special .implicit (.timeZone (.interval v leading fields none))) => do
    return if ← intervalOverflow? v leading fields then "22015" else "22007"
  | _ => none

def refute? (s : Statement) : Option {code // failure? s = some code} :=
  match failure? s with
  | some code => some ⟨code,rfl⟩
  | none => none

def conditions : Statement → List String
  | .guc _ => settingsConditions
  | .loadLibrary f =>
    [s!"Fresh backend with default dynamic_library_path, no preloads and neither '{f}' nor '{f}.so' installed in the PostgreSQL library directory."]
  | .replicationDDL _ =>
    ["Standalone superuser command outside a transaction with stock libpq 16, empty subscription catalogs and no extensions."]
  | _ => ["Standalone bootstrap superuser in postgres with public empty, only plpgsql installed and no foreign servers, wrappers or event triggers."]

/-- The shape of SHOW ALL is independent of the number of settings
and their backend-specific values. In the idle bootstrap environment
there are no overrides for RESET ALL to undo. -/
inductive Registry : GucCommand → String → List SelectContract.OutputColumn → Prop where
  | show : Registry .showAll "SHOW"
      [⟨"name",⟨.text,false⟩,some .databaseDefault⟩,⟨"setting",⟨.text,true⟩,some .databaseDefault⟩,
       ⟨"description",⟨.text,true⟩,some .databaseDefault⟩]
  | reset : Registry .resetAll "RESET" []

def registry? (cmd : GucCommand) :
    Option {p : String × List SelectContract.OutputColumn // Registry cmd p.1 p.2} :=
  match cmd with
  | .showAll => some ⟨("SHOW",[⟨"name",⟨.text,false⟩,some .databaseDefault⟩,
      ⟨"setting",⟨.text,true⟩,some .databaseDefault⟩,⟨"description",⟨.text,true⟩,some .databaseDefault⟩]),.show⟩
  | .resetAll => some ⟨("RESET",[]),.reset⟩
  | _ => none

end SQLean.InitialCatalog.EarlyUtility
