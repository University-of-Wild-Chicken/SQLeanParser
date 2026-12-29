import SQLean.StoredItems
import SQLean.StoredTransform

namespace SQLean.Tests.StoredItems
open Advanced SQLean.StoredItems

private def key (term : IndexKeyTerm) : WrittenIndexKey :=
  ⟨term,none,none,[],none,none⟩

private def index (term : IndexKeyTerm) : CreateIndexDefinition :=
  ⟨false,false,false,none,{name := "t"},none,[key term],[],none,[],none,none⟩

example : ¬ Nonempty (IndexDefinitionContract.Certificate p tabs indexes layout
    (index (.expression (.unary .not (.isNull .setToDefault true))))) :=
  Refuted.excludesIndex (.head (.negated .nullTest))

example : ¬ Nonempty (IndexDefinitionContract.Certificate p tabs indexes layout
    (index (.expression (.contextValue .currentDate)))) :=
  StaticShape.excludesIndex (d := .contextKey) rfl

example : ¬ Nonempty (IndexDefinitionContract.Certificate p tabs indexes layout
    {index (.column "a") with includes := [key (.expression (.column none "b"))]}) :=
  StaticShape.excludesIndex (d := .includeExpression) rfl

example : ¬ Nonempty (IndexDefinitionContract.Certificate p tabs indexes layout
    {index (.column "a") with storage := [⟨none,"fillfactor",none⟩]}) :=
  StaticShape.excludesIndex (d := .storageOption) rfl

private def stats (conditional : Bool) (fields : List StatisticsElement) : StatisticsDDL :=
  .createSources ["s"] conditional [] fields [.relation {name := "t"} none [] none]

example : ¬ Nonempty (StatisticsContract.Certificate p tabs roles state
    (stats true [.column "unbound",.expression .setToDefault])) :=
  Refuted.excludesStatistics (.tail (.head .bare))

example : ¬ Nonempty (StatisticsContract.Certificate p tabs roles state
    (stats false [.column "a",.column "a"])) :=
  StaticShape.excludesStatistics (d := .dimensions) rfl

example : ¬ Nonempty (StatisticsContract.Certificate p tabs roles state
    (stats false [.column "a"])) :=
  StaticShape.excludesStatistics (d := .dimensions) rfl

example : StaticShape.statisticsDefect (stats true [.column "a"]) = none := rfl

example : StatisticsContract.expressionItems [.column "unbound",.expression (.contextValue .currentDate)] =
    [.expression (.contextValue .currentDate) none] := rfl

private def names : StoredTransform.Names :=
  ⟨"postgres",["pg_catalog","public"],["pg_catalog","public"],["f"],[],[],[],[],[]⟩

example : names.missing StoredTransform.Names.routines "unlisted" = false := rfl
example : names.missing StoredTransform.Names.routines "f" = true := rfl
example : names.classFailure ["ext","f"] = some "3F000" := rfl
example : names.classFailure ["public","f"] = some "42704" := rfl
example : names.classFailure ["pg_temp","f"] = none := rfl

end SQLean.Tests.StoredItems
