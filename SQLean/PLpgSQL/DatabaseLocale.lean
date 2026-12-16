import SQLean.PLpgSQL.Initial

/-! A dynamic CREATE COLLATION constructed from the unique pg_database
row. The selected provider, namespace, existing rows and allocator are
supplied independently. The entire generated command goes through the
PostgreSQL grammar and collation transition before reporting any effect. -/
namespace SQLean.PLpgSQL.DatabaseLocale
open Advanced CollationDefinitionContract
open Lean (Json toJson)

structure Database where
  database : String
  encoding : String
  provider : String
  collate : String
  ctype : String
  icu : Option String
  deriving Lean.FromJson, Lean.ToJson

private def localeName (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 128 && s.toList.all
    (fun c => c.isAlphanum || ['-','_','.','@','='].contains c)

def Database.agrees (d : Database) (s : State) :=
  d.database == s.names.database && d.encoding == s.encoding && s.encoding == "UTF8" &&
    ((d.provider == "c" && d.icu.isNone) || (d.provider == "i" && d.icu.isSome)) &&
    localeName d.collate && localeName d.ctype && d.icu.all localeName &&
    s.names.searchPath == ["public"] && s.names.creationSchema == some "public" &&
    s.names.schemas.contains "public" && s.names.usable.contains "public" &&
    s.providers.all (fun f => f.provider != "i" || f.loadError.isSome ||
      !f.encodingCompatible || (f.canonicalIcu.isSome && f.actualVersion.isSome)) &&
    legal s

inductive Field where
  | selected | collate | ctype
  deriving BEq, DecidableEq

def read (d : Database) : Field → Option String
  | .selected => if d.provider == "i" then d.icu else some d.collate
  | .collate => some d.collate
  | .ctype => some d.ctype

theorem icu (d : Database) (chosen : d.provider = "i") : read d .selected = d.icu := by
  simp [read,chosen]

theorem libc (d : Database) (chosen : d.provider = "c") :
    read d .selected = read d .collate := by simp [read,chosen]

private def projection? (q : Advanced.Query) : Option Field := do
  let .select s := q.body | none
  let [.expression item none] := s.items | none
  let col := fun n => Advanced.Expr.column none n none
  let sel : Advanced.Select := {
    items := s.items
    source := some (.table "pg_database" none [] none)
    whereClause := some (.binary .eq (col "datname") (.call ["current_database"] []))}
  guard (q == {body := .select sel})
  if item == col "datcollate" then return .collate
  if item == col "datctype" then return .ctype
  guard (item == .caseExpr none [(.binary .eq (col "datlocprovider") (.literal (.text "i")),
    col "daticulocale")] (some (col "datcollate")))
  return .selected

inductive Fragment where
  | literal (s : String)
  | quoted (field : Field)
  deriving DecidableEq

private def fragments : Nat → Advanced.Expr → Option (List Fragment)
  | 0,_ => none
  | _+1,.literal (.text s) => some [.literal s]
  | _+1,.call ["quote_literal"] [.scalarQuery q] => do return [.quoted (← projection? q)]
  | n+1,.concat a b => do return (← fragments n a) ++ (← fragments n b)
  | _,_ => none

inductive Mode where
  | icu | libc | components

def Mode.label : Mode → String
  | .icu => "icu"
  | .libc => "libc"
  | .components => "lc_collate+lc_ctype"

structure Plan where
  name : Name
  mode : Mode

private def start (n : Name) (m : Mode) :=
  "CREATE COLLATION " ++ n ++ match m with
    | .icu => " (provider = icu, locale = "
    | .libc => " (locale = "
    | .components => " (lc_collate = "

private def plan? (p : PLProgram) : Option Plan := do
  let .executeSQL (.runtime e) [] .discard .done := p | none
  let .literal text :: tail ← fragments 32 e | none
  let "CREATE" :: "COLLATION" :: n :: _ := text.splitOn " " | none
  guard (TableNamespace.idOK n)
  let mode ← match tail with
    | [.quoted .selected,.literal ");"] => some Mode.icu
    | [.quoted .collate,.literal ");"] => some Mode.libc
    | [.quoted .collate,.literal ", lc_ctype = ",.quoted .ctype,.literal ");"] => some Mode.components
    | _ => none
  guard (text == start n mode)
  return ⟨n,mode⟩

private def quoted (s : String) := "'" ++ s ++ "'"

def Plan.parts (p : Plan) : List Fragment :=
  .literal (start p.name p.mode) :: match p.mode with
    | .icu => [.quoted .selected,.literal ");"]
    | .libc => [.quoted .collate,.literal ");"]
    | .components => [.quoted .collate,.literal ", lc_ctype = ",.quoted .ctype,.literal ");"]

def render (d : Database) : List Fragment → Option String
  | [] => some ""
  | .literal s :: xs => (render d xs).map (s ++ ·)
  | .quoted f :: xs => do return quoted (← read d f) ++ (← render d xs)

def Plan.command (p : Plan) (d : Database) := render d p.parts

def projection : PLProgram → Option (List Fragment)
  | .executeSQL (.runtime e) [] .discard .done => fragments 32 e
  | _ => none

def evaluate (p : PLProgram) (d : Database) := (projection p).bind (render d)

private def parse? (sql : String) : Option CreateCollation := do
  let tree ← (PostgresGrammar.parse sql).toOption
  guard (PostgresGrammar.ReductionErrors.first tree.lexical.pieces tree.grammatical.tree).isNone
  let .createCollation c ← (Advanced.parse sql).toOption | none
  return c

structure Open (p : PLProgram) where
  plan : Plan
  expression : plan? p = some plan
  projections : projection p = some plan.parts

theorem Open.correct (w : Open p) (d : Database) :
    evaluate p d = w.plan.command d := by
  rw [evaluate,w.projections]
  rfl

def certify (p : PLProgram) : Option (Open p) :=
  match h : plan? p with
  | some plan =>
    if parts : projection p = some plan.parts then some ⟨plan,h,parts⟩ else none
  | _ => none

private def environment? (schema : String) : Option (Database × State) := do
  let doc ← (Json.parse schema).toOption
  let d ← (doc.getObjValAs? Database "plpgsqlDatabaseLocale").toOption
  let some s ← (CollationDefinitionContract.decode schema).toOption | none
  guard (doc == Json.mkObj [("tables",.arr #[]),("plpgsqlDatabaseLocale",toJson d),
    ("collationDefinitionState",toJson s)] && d.agrees s)
  return (d,s)

inductive Decision (s : State) (c : CreateCollation) where
  | valid (proof : CollationDefinitionContract.Certificate (some s) c)
  | invalid (state : String) (refuted : CollationDefinitionContract.apply s c = .error (.sql state))

theorem excludes {s c state} (failure : CollationDefinitionContract.apply s c = .error (.sql state)) :
    ¬ Nonempty (CollationDefinitionContract.Certificate (some s) c) := by
  rintro ⟨proof⟩
  exact sqlstate_excludes_certificate s c state failure proof

structure Execution (p : PLProgram) (schema : String) where
  openBody : Open p
  database : Database
  state : State
  supplied : environment? schema = some (database,state)
  sql : String
  generated : openBody.plan.command database = some sql
  command : CreateCollation
  parsed : parse? sql = some command
  target : command.name = [openBody.plan.name]
  decision : Decision state command

theorem Execution.evaluated (e : Execution p schema) :
    evaluate p e.database = some e.sql :=
  (e.openBody.correct e.database).trans e.generated

def execute? (w : Open p) (schema : String) : Option (Execution p schema) := do
  match supplied : environment? schema with
  | none => none
  | some (d,s) =>
    match generated : w.plan.command d with
    | none => none
    | some sql =>
      match parsed : parse? sql with
      | none => none
      | some c =>
        if target : c.name = [w.plan.name] then
          let outcome ← match effect : CollationDefinitionContract.apply s c with
            | .ok _ => do
              let proof ← (CollationDefinitionContract.check (some s) c 512).toOption
              pure (Decision.valid proof)
            | .error (.sql state) => some (.invalid state effect)
            | _ => none
          return ⟨w,d,s,supplied,sql,generated,c,parsed,target,outcome⟩
        none

def conditions := [
  "The unique pg_database row describes current_database() in UTF8. The public namespace is active with implicit pg_catalog lookup, stock quote_literal, and no shadowing relations.",
  "Use the supplied visible collation inventory, provider observations, privileges and fresh OID. There is no concurrent DDL, extension context, read-only transaction or interfering event trigger."]

def Open.report (w : Open p) :=
  Json.mkObj [("kind","database-locale"),("stage","inline-execution"),("target",toJson w.plan.name),
    ("mode",toJson w.plan.mode.label),("conditions",toJson conditions),
    ("obligations",toJson ["Supply the matching database row, provider availability and complete target-name inventory.",
      "Supply a fresh collation OID for successful creation. Locale strings must use the unescaped ASCII subset."])]

def Execution.fields (e : Execution p schema) : List (String × Json) :=
  [("dynamicCollation",Json.mkObj [("mode",toJson e.openBody.plan.mode.label),
    ("target",toJson e.openBody.plan.name),("sql",toJson e.sql)])] ++
    match e.decision with
    | .valid proof => [("outputCollationDefinitionState",toJson proof.after)]
    | .invalid .. => []

def Execution.issue (e : Execution p schema) : Option SelectContract.Diagnostic :=
  match e.decision with
  | .valid _ => none
  | .invalid state _ => some ⟨"postgresql." ++ state,"The generated collation declaration fails in this inventory"⟩

end SQLean.PLpgSQL.DatabaseLocale
