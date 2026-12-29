import SQLean.DDLContract.CreationRequirementJson

namespace SQLean.Tests.TableShapeFailures
open Advanced DDLContract DDLContract.CreationPrerequisites DDLContract.DeclarationShape

private def parent : TableDefinitionRef := ⟨none,"parent"⟩
private def testBound (b : TablePartitionBound) : CreateTable :=
  {name := "child", columns := [], options := {origin := .partition parent b}}

example : ¬ Nonempty (TableStorage.Certificate p ts ps s st (testBound (.hash 8 8))) :=
  TableStorage.excludesCertificate (issue := .boundShape) (by decide)
example : Admissible {testBound (.hash 0 0) with ifNotExists := true} := .skip rfl
#guard (defect (testBound (.hash 8 7))).isNone
#guard defect (testBound (.range [.minimum,.maximum] [.maximum,.maximum])) matches some .boundShape
#guard defect (testBound (.range [.minimum] [.maximum,.maximum])) matches some .boundShape
#guard defect (testBound (.range [.value .null] [.maximum])) matches some .boundShape
#guard (defect (testBound (.list [.null]))).isNone

private def row (base := "a") : CreateTable :=
  let a : Column := {name := base,type := ⟨.int,[]⟩}
  let b : Column := {name := "b",type := ⟨.int,[]⟩}
  let rules := [TableRule.mk none (.generated (.column none base none)) []]
  {name := "t", columns := [a,b], options := {declarations := [.column a [],.column b rules]}}

private def partition (t : CreateTable) (key : Advanced.Expr) : CreateTable :=
  {t with options.partitionBy := some ("range",[⟨.expression key,none,none⟩])}

#guard badBinding (partition (row "a") (.column none "b"))
#guard badBinding (partition (row "a") (.isNull (.column none "t") true))
#guard !badBinding (partition (row "t") (.column none "t"))
#guard !badBinding (partition (row "a") (.call ["a"] [.column none "t"]))
#guard !badBinding (partition {row "a" with options.inherits := [parent]} (.column none "t"))
#guard !badReference (row "a") .generation "tableoid"
#guard badReference (row "a") .partition "tableoid"
#guard !badReference (row "a") .check "b"

private def actions : List AlterAction := [.dropColumn "a",.dropColumn "b"]
private def cmd := Advanced.Statement.alterTable "q" actions
example : EarlyFailure [] cmd "42P01" := .missing (by decide) rfl rfl
example : ¬ Occupant [] "q" := noOccupant rfl rfl
#guard (earlyFailure? [] cmd).isSome
#guard (earlyFailure? [{name := "q",columns := []}] cmd).isNone
#guard (earlyFailure? [{name := "t",columns := [],primaryKey := ["a"]}] cmd).isNone
#guard (earlyFailure? [{name := "t",columns := [],namedKeys := [("q",["a"])]}] cmd).isNone

end SQLean.Tests.TableShapeFailures
