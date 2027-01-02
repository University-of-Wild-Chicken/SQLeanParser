import SQLean.RelationAlterContract.Checker
import SQLean.RelationAlterContract.Json
import SQLean.StatementContract
import SQLean.AdvancedParser
import Tests.Support

namespace SQLean.Tests
open Advanced RelationAlterContract

def checkRelationAlterationRefutations (schemaFile casesFile : String) : IO Nat := do
  let some s ← expectOk "relation alteration catalog" (RelationAlterContract.decode (← IO.FS.readFile schemaFile))
    | throw (IO.userError "missing relation alteration catalog")
  SQLean.Tests.assert (legal s) "malformed relation alteration catalog"
  let j ← expectOk "relation alteration refutations" (Lean.Json.parse (← IO.FS.readFile casesFile))
  let cases : List (String × String) ← expectOk "relation alteration observations" (Lean.fromJson? j)
  for (sql,code) in cases do
    let statement ← expectOk sql (Advanced.parse sql)
    let cmd ← match statement with
      | .relationAlteration cmd => pure cmd
      | .alterTable table actions =>
        let some cmd := bindAttribute table actions | throw (IO.userError sql)
        pure cmd
      | _ => throw (IO.userError sql)
    let some ⟨_rejection⟩ := refute? s cmd code | throw (IO.userError s!"missing {code} proof for {sql}")
  return cases.length
end SQLean.Tests

namespace SQLean.Tests.RelationChecks
open Advanced RelationAlterContract

private def item : TypeId := ⟨"public","item"⟩

-- A dropped column left a hole at attnum 1. The only live column is nullable.
private def snapshot (empty : Bool) (data : Option (List (Option Int)) := none)
    (stock := true) : State :=
  let column : Attribute := ⟨"n","int4",2,false,"","",none,[],[]⟩
  let heap : Relation := {(default : Relation) with
    id := item, kind := "r", owned := true, empty := empty,
    physicalSlots := 2, columns := [column], constraints := [],
    tablespace := "pg_default", accessMethod := some "heap"}
  let field : InheritanceField := ⟨⟨"n",23,-1,0⟩,0,true⟩
  let links : TableLinks := {(default : TableLinks) with id := item, fields := [field], permanent := true}
  let env : Environment := ⟨"owner","owner",["owner"],[(item,"owner")],stock,[],[]⟩
  let facts : Relationships := {(default : Relationships) with
    tables := [links], environment := some env,
    int4Values := data.map fun vs => [⟨item,"n",vs⟩]}
  {(default : State) with
    database := "db", schemas := ["pg_catalog","public"], usableSchemas := ["pg_catalog","public"],
    searchPath := ["pg_catalog","public"], closedNames := ["item"], relations := [heap],
    tablespaces := ["pg_default"], defaultSpace := "pg_default", methods := ["heap"],
    relationships := some facts}

private def command? (sql : String) : Option RelationAlteration := do
  match ← (Advanced.parse sql).toOption with
  | .relationAlteration cmd => return cmd
  | .alterTable table actions => bindAttribute table actions
  | _ => none

private def successor? (s : State) (sql : String) : Option State := do
  let cmd ← command? sql
  let .accepted cert := decideRelation s cmd | none
  return cert.after

private def deferred (s : State) (sql : String) : Bool :=
  (command? sql).any fun cmd => decideRelation s cmd matches .uncovered _

-- refute? supplies both the SQLSTATE and a proof that no successor exists.
private def refused (s : State) (sql code : String) : Bool :=
  (command? sql).any fun cmd => (refute? s cmd code).isSome

private def withCheck (s : State) (validated : Bool) : State :=
  {s with relations := s.relations.map fun r =>
    {r with constraints := [⟨"nonnegative","c",validated,false,false,true⟩]}}

private def add := "ALTER TABLE item ADD CONSTRAINT nonnegative CHECK (n >= 0)"
private def reversed := "ALTER TABLE item ADD CONSTRAINT nonnegative CHECK (0 <= n)"
private def good := snapshot false (some [some 0,none,some 2147483647])
private def bad := snapshot false (some [none,some (-1),some 0])

#guard successor? (snapshot true) add == some (withCheck (snapshot true) true)
#guard deferred (snapshot false) add
#guard successor? good add == some (withCheck good true)
#guard successor? good reversed == some (withCheck good true)
#guard refused bad add "23514"
#guard refused bad reversed "23514"
#guard successor? bad (add ++ " NOT VALID") == some (withCheck bad false)
#guard refused (withCheck good true) add "42710"
#guard refused good "ALTER TABLE item ADD CONSTRAINT missing CHECK (absent >= 0)" "42703"
#guard deferred (snapshot true none false) add
#guard deferred (snapshot false (some [])) add
#guard deferred (snapshot true (some [some 1])) add
#guard deferred (snapshot false (some [some 2147483648])) add

-- A subsequently added column with the same name must not inherit old values.
#guard (successor? good "ALTER TABLE item DROP COLUMN n CASCADE").any fun after =>
  (after.relationships.bind (·.int4Values)) == some [] &&
  after.relations.any (fun r => r.id == item && r.columns.isEmpty && r.physicalSlots == 2)

end SQLean.Tests.RelationChecks

namespace SQLean.Tests.RelationChecks.UniqueConstraints
open Advanced RelationAlterContract

private def keyId : TypeId := ⟨"public","n_key"⟩
private def closed (s : State) : State := {s with closedNames := ["item","n_key"]}
private def fresh := closed (snapshot true)
private def nulls := closed (snapshot false (some [none,some 1,none]))
private def duplicates := closed (snapshot false (some [some 3,none,some 3]))
private def ordinary := "ALTER TABLE item ADD CONSTRAINT n_key UNIQUE (n)"
private def distinctNulls := "ALTER TABLE item ADD CONSTRAINT n_key UNIQUE NULLS DISTINCT (n)"
private def equalNulls := "ALTER TABLE item ADD CONSTRAINT n_key UNIQUE NULLS NOT DISTINCT (n)"
private def removeKey := "ALTER TABLE item DROP CONSTRAINT n_key"

-- The first index attribute points to the second physical heap slot.
private def link (equal : Bool) : UniqueIndex := ⟨item,"n_key",keyId,"n",2,equal,false⟩

private def roundTrip (s : State) (sql : String) (equal : Bool) : Bool := Id.run do
  let some after := successor? s sql | return false
  let [heap,idx] := after.relations | return false
  let [key] := heap.constraints | return false
  let [col] := idx.columns | return false
  let some facts := after.relationships | return false
  return heap.id == item && key.name == "n_key" && key.kind == "u" && key.validated &&
    !key.deferrable && !key.deferred && idx.id == keyId && idx.kind == "i" &&
    idx.accessMethod == some "btree" && col.name == "n" && col.type == "int4" && col.ordinal == 1 &&
    facts.indexes == [⟨keyId,item,true,false,true,false⟩] &&
    facts.uniqueIndexes == some [link equal] && successor? after removeKey == some s

#guard roundTrip fresh ordinary false
#guard roundTrip nulls ordinary false
#guard roundTrip nulls distinctNulls false
#guard roundTrip (closed good) equalNulls true
#guard refused nulls equalNulls "23505"
#guard refused duplicates ordinary "23505"
#guard refused duplicates distinctNulls "23505"
#guard refused duplicates equalNulls "23505"
-- A name collision occurs before checking the existing rows for duplicates.
#guard refused duplicates "ALTER TABLE item ADD CONSTRAINT item UNIQUE (n)" "42P07"
#guard refused duplicates "ALTER TABLE item ADD CONSTRAINT item UNIQUE (absent)" "42703"
#guard refused {withCheck duplicates true with closedNames := ["item","nonnegative"]}
  "ALTER TABLE item ADD CONSTRAINT nonnegative UNIQUE (n)" "42710"
#guard deferred (snapshot true) ordinary
#guard deferred (closed (snapshot false)) ordinary
#guard deferred (closed (snapshot true none false)) ordinary

-- An index with the same name does not establish the ownership dependency.
private def dropDeferred (links : Option (List UniqueIndex)) : Bool :=
  (successor? fresh ordinary).any fun after =>
    deferred {after with relationships := after.relationships.map fun l =>
      {l with uniqueIndexes := links}} removeKey

#guard dropDeferred none
#guard dropDeferred (some [{link false with attnum := 1}])

-- Switching the claimed NULL treatment contradicts the stored key values.
#guard (successor? nulls ordinary).any fun after =>
  deferred {after with relationships := after.relationships.map fun l =>
    {l with uniqueIndexes := some [link true]}} removeKey

private def inspectRename? (s : State) (sql : String) : Option (Except String State) := do
  let .objectRename cmd ← (Advanced.parse sql).toOption | none
  let source := (Lean.Json.mkObj [("tables",Lean.Json.arr #[]),("relationAlterState",Lean.toJson s)]).compress
  let checked ← ConstraintRename.inspect? source cmd
  match checked.decision with
  | .accepted cert => return .ok cert.after
  | .rejected code _ _ _ => return .error code

private def moveKey := "ALTER TABLE item RENAME CONSTRAINT n_key TO moved"
private def moveIndex := "ALTER INDEX public.n_key RENAME TO moved"
private def initial := {nulls with superuser := true, closedNames := ["item","n_key","moved"]}

private def publicRename? (s : State) (sql : String) : Option State := do
  let ctx : StatementContract.Context := {relationAlterState := some s}
  let checked ← (StatementContract.parsePostgreSQL ctx sql).toOption
  let ⟨.objectRename cmd,_,cert⟩ := checked.typed | none
  let result : ConstraintRename.Certificate s cmd := cert
  return result.after

#guard (inspectRename? initial "ALTER INDEX IF EXISTS n_key RENAME TO moved").any fun result =>
  result.toOption == some initial
#guard inspectRename? initial "ALTER TABLE IF EXISTS item RENAME CONSTRAINT n_key TO moved"
  matches some (.error "42704")

-- Both routes move all the names, leaving attnum 2, nullable data and
-- the index attribute in slot 1. DROP consumes that exact successor.
#guard Id.run do
  let some keyed := successor? initial ordinary | return false
  let some (.ok a) := inspectRename? keyed moveKey | return false
  let some (.ok b) := inspectRename? keyed moveIndex | return false
  let some links := a.relationships | return false
  let changed := {link false with constraintName := "moved", index := ⟨"public","moved"⟩}
  return a == b && publicRename? keyed moveKey == some a && publicRename? keyed moveIndex == some b &&
    links.uniqueIndexes == some [changed] &&
    successor? a "ALTER TABLE item DROP CONSTRAINT moved" == some initial

#guard (successor? initial ordinary).any fun s =>
  let openName := {s with closedNames := ["item","n_key"]}
  let unknown := {s with relationships := s.relationships.map fun l => {l with uniqueIndexes := none}}
  (inspectRename? openName moveKey).isNone && (inspectRename? unknown moveKey).isNone &&
    (inspectRename? unknown moveIndex).isNone && (inspectRename? {s with superuser := false} moveIndex).isNone &&
    (inspectRename? s "ALTER INDEX n_key RENAME TO item" matches some (.error "42P07"))

private def indexResult (s : State) (sql : String) : String :=
  let ctx : StatementContract.Context := {relationAlterState := some s}
  match StatementContract.parsePostgreSQL ctx sql with
  | .error (.typed (.contract (.invalid d))) => d.code
  | .error (.typed (.contract (.unsupported _))) => "unsupported"
  | _ => "unexpected"

-- Ownership follows both rename routes. IF EXISTS does not suppress
-- the dependency error, and CASCADE does not change the deletion root.
#guard (successor? initial ordinary).any fun s =>
  let unknown := {s with relationships := s.relationships.map fun l => {l with uniqueIndexes := none}}
  let broken := {s with relationships := s.relationships.map fun l =>
    {l with uniqueIndexes := some [{link false with attnum := 1}]}}
  let sql := "DROP INDEX n_key"
  indexResult s sql == "postgresql.2BP01" &&
    indexResult unknown sql == "unsupported" && indexResult broken sql == "unsupported" &&
    indexResult s "DROP INDEX n_key, missing" == "unsupported" &&
    indexResult s "DROP INDEX CONCURRENTLY n_key" == "unsupported" &&
    [moveKey,moveIndex].all fun rename => (publicRename? s rename).any fun after =>
      indexResult after sql == "unsupported" &&
      indexResult after "DROP INDEX IF EXISTS public.moved CASCADE" == "postgresql.2BP01"

-- A CHECK does not claim a relation name, even when the table has it.
#guard (successor? initial (add ++ " NOT VALID")).any fun s =>
  let sql := "ALTER TABLE item RENAME CONSTRAINT nonnegative TO item"
  match inspectRename? s sql with
  | some (.ok after) =>
    after.relationships == s.relationships &&
    after.relations.any (fun r => r.constraints == [⟨"item","c",false,false,false,true⟩]) &&
    (inspectRename? after sql matches some (.error "42704"))
  | _ => false

-- Tracking a CHECK is opt-in. A nonempty table and a constraint flag
-- alone do not identify the expression, even with all row data present.
private def tracking (s : State) (defs : List Int4Check := []) : State :=
  {s with superuser := true, relationships := s.relationships.map fun l =>
    {l with int4Checks := some defs}}

private def nonnegative : Int4Check := ⟨item,"nonnegative","n",2,525,true,0⟩
private def validate := "ALTER TABLE item VALIDATE CONSTRAINT nonnegative"

#guard deferred (withCheck good false) validate
#guard deferred (tracking (withCheck bad false)) validate
#guard deferred (tracking (withCheck good false) [{nonnegative with attnum := 1}]) validate
#guard deferred (tracking (withCheck bad true) [nonnegative]) validate

#guard (successor? (tracking (snapshot false)) (add ++ " NOT VALID")).any fun s =>
  s == tracking (withCheck (snapshot false) false) [nonnegative] && deferred s validate

#guard (successor? (tracking good) (add ++ " NOT VALID")).any fun s =>
  let expected := tracking (withCheck good true) [nonnegative]
  successor? s validate == some expected && successor? expected validate == some expected

#guard (successor? (tracking bad) (add ++ " NOT VALID")).any fun s =>
  let sql := "ALTER TABLE item RENAME CONSTRAINT nonnegative TO moved"
  s == tracking (withCheck bad false) [nonnegative] && refused s validate "23514" &&
    (publicRename? s sql).any fun renamed =>
      (renamed.relationships.bind (·.int4Checks)) == some [{nonnegative with constraintName := "moved"}] &&
      refused renamed validate "42704" &&
      refused renamed "ALTER TABLE item VALIDATE CONSTRAINT moved" "23514" &&
      deferred renamed "ALTER TABLE item DROP COLUMN n CASCADE" &&
      successor? renamed "ALTER TABLE item DROP CONSTRAINT moved" == some (tracking bad)

end SQLean.Tests.RelationChecks.UniqueConstraints
