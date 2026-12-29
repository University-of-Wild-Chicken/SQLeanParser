import SQLean.SequenceContract.PrerequisiteJson
import SQLean.SequenceContract.Checker
import SQLean.AdvancedParser
import SQLean.AdvancedPretty
import Tests.Support

namespace SQLean.Tests
open Advanced SequenceContract

example : parameters none [.asType .smallint,.increment (-3)] =
    ⟨.smallint,-3,-32768,-1,-1,-1,false,1,false⟩ := by decide

example : parameters (some {last := 32, called := true}) [.start 8,.restart none] =
    {({} : Parameters) with start := 8, last := 8} := by decide

example {cmd tables schemas roles types seqs} (c : Certificate tables schemas roles types seqs cmd) :
    Transition c.before tables c.actor cmd c.output := c.valid

example : scanIssue [] [.numericLiteral .cache "1.25",.cycle true,.cycle false,.logged true] =
    some .duplicate := by decide

example : parameterIssue none [.numericLiteral .cache "1.25",.increment 0] =
    some .bounds := by decide

example : parameterIssue none [.start 9223372036854775808] =
    some .overflow := by decide

example (s : State) (closed : "int8" ∈ s.sequences.closedTypeNames)
    (visible : shadowed s "int8" = false) :
    bindAlias s (.asNamed ["int8"]) = .asType .bigint := by
  simp [bindAlias,closed,visible,integerAlias?]

example (s : State) (hidden : shadowed s "int8" = true) :
    regularOption (bindAlias s (.asNamed ["int8"])) = false := by
  simp [bindAlias,hidden,regularOption]

example (c : Certificate tables schemas roles types seqs cmd grants) :
    Prerequisites.Required c.before c.actor cmd c.output := Prerequisites.required c

example (c : Certificate tables schemas roles types seqs cmd grants)
    (issue : Prerequisites.defect cmd = some why) : False := Prerequisites.excludes issue c

example : Prerequisites.defect ⟨false,true,⟨none,"s"⟩,[.cycle true,.cycle false],.permanent⟩ = none := by decide
example : Prerequisites.defect ⟨false,false,⟨none,"s"⟩,[.cycle true,.cycle false],.permanent⟩ =
    some .repeated := by decide
example : Prerequisites.defect ⟨false,false,⟨none,"s"⟩,[.owned (some ⟨⟨none,"s"⟩,"c"⟩)],.permanent⟩ =
    some .selfOwnership := by decide
example : Prerequisites.defect ⟨false,false,⟨none,"s"⟩,[.asNamed ["unresolved"]],.permanent⟩ = none := by decide
example : Prerequisites.defect ⟨true,false,⟨none,"s"⟩,[.asNamed ["int2"],.maximum (some 32768)],.permanent⟩ =
    none := by decide
example : Prerequisites.defect ⟨false,false,⟨none,"s"⟩,[.cache 0],.permanent⟩ = some .cache := by decide

def sequenceContractTests : IO Nat := do
  let schema : SchemaContract.Context := ⟨["root"],"root","root",true,["root"],[⟨"seq","root"⟩]⟩
  let roles : RoleContract.Catalog := {bootstrap := "root", entries := [{name := "root", flags := [.superuser], admin := true, dropClear := true, passwordFree := true}], memberships := none}
  let types : NominalContract.Snapshot := ⟨["pg_catalog","seq"],[],[],[],["seq"],some "seq",none⟩
  let inv : Inventory := ⟨"root",["counter","missing"],["seq"],["seq"],["seq"],[],[],none,false,[]⟩
  let mut state : State := ⟨⟨schema,roles⟩,types,inv⟩
  for src in ["CREATE SEQUENCE counter AS SMALLINT INCREMENT BY -2", "ALTER SEQUENCE seq.counter START WITH -7 RESTART",
      "ALTER SEQUENCE counter AS BIGINT NO MINVALUE CACHE 9 CYCLE", "CREATE SEQUENCE IF NOT EXISTS counter INCREMENT 0",
      "ALTER SEQUENCE IF EXISTS missing RESTART"] do
    let .sequenceDDL cmd ← expectOk src (Advanced.parse src) | throw (IO.userError "missing sequence DDL")
    let rendered ← expectOk src (Advanced.parse (Advanced.renderPostgres (.sequenceDDL cmd)))
    unless rendered == .sequenceDDL cmd do throw (IO.userError "sequence render identity")
    let cert ← expectOk src ((check [] (some state.roles.schema) (some state.roles.roles) (some state.types) (some state.sequences) cmd).mapError reprStr)
    state := cert.output
  unless state.sequences.entries.head?.any (fun e => e.params.last == -7 && e.params.min == lower .bigint && e.params.cache == 9) do
    throw (IO.userError "sequence successor")
  unless NominalContract.relationFor state.types "counter" == some ⟨"seq","counter"⟩ do
    throw (IO.userError "created sequence does not resolve as regclass")
  let target : SequenceName := ⟨none,"missing"⟩
  let customized := {state.sequences with defaultAclSchemas := []}
  let useACL := fun cmd => check [] (some state.roles.schema) (some state.roles.roles) (some state.types) (some customized) cmd
  match useACL ⟨true,false,target,[],.permanent⟩ with
  | .error (.unsupported d) => SQLean.Tests.assert (d.code == "sequence.default_acl") "customized sequence defaults"
  | _ => throw (IO.userError "customized default sequence ACL unexpectedly certified")
  let existing ← expectOk "skip existing sequence" ((useACL ⟨true,true,⟨none,"counter"⟩,[.increment 0],.permanent⟩).mapError reprStr)
  SQLean.Tests.assert (existing.output == existing.before) "conditional skip altered an existing sequence"
  return 7
end SQLean.Tests
