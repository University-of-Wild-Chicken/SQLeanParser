import SQLean.PLpgSQL.SeriesPlanning

namespace SQLean.Tests.PLpgSQLSeriesPlanning
open SQLean PLpgSQL PLpgSQL.StreamTransfer PLpgSQL.SeriesPlanning
open Lean (Json)

private def cols := fields [.text,.int32,.bool]
private def wrong := fields [.text,.int64,.bool]
private def f : Candidate := ⟨.text,.text⟩
private def g : Candidate := ⟨.char [],.int64⟩
private def h : Candidate := ⟨.varchar [],.text⟩

#guard decideMap [] wrong true == some (.lookup "42883")
#guard decideMap [g,h] wrong true == some (.lookup "42725")
#guard decideMap [g,f,h] wrong true == some .receiver
#guard decideMap [g,f,h] cols false == none
#guard decideMap [g,f,h] cols true == some .emptySeries
#guard decideMap [g] cols false == some .receiver
#guard decideMap [h] cols true == some .emptySeries
#guard decideBounds true true == some (.nullBound 1)
#guard decideBounds false true == some (.nullBound 2)
#guard decideBounds false false == none

private def doc (s : String) := (Json.parse s).toOption.getD .null
private def series := derive? (.mapped "t" "f" 8 2) "t" cols
private def bounds := derive? (.sequence "t" "s") "t" cols

#guard series (doc "{}") == none
#guard series (doc "{\"plpgsqlRowSource\":{\"function\":\"f\",\"candidates\":[]}}") == some (.lookup "42883")
#guard series (doc "{\"plpgsqlRowSource\":{\"function\":\"g\",\"candidates\":[]}}") == none
#guard series (doc "{\"plpgsqlRowSource\":{\"function\":\"f\",\"candidates\":[],\"calls\":[]}}") == none
#guard bounds (doc "{\"routineInvocationNulls\":[true,true]}") == some (.nullBound 1)
#guard bounds (doc "{\"routineInvocationNulls\":[true]}") == none
#guard bounds (doc "{\"routineInvocationNulls\":[true,false],\"routineInvocationArguments\":[0,1]}") == none

example (keys : List Int) (calls : Observations) (result : StreamTransfer.Outcome) :
    project [g,f,h] wrong keys calls = some result ↔ calls = [] ∧ result = .error "42804" := by
  exact completion (cs := [g,f,h]) (columns := wrong) (n := false)
    (d := .receiver) (by decide) (by simp)

private def inspect (decl : String) : Option Decision := do
  let .ok (.routine r) := Advanced.parse decl | none
  let p ← RowEntry.plan? r
  let t : Advanced.CatalogTable := {
    schema := some "public", name := "triple", exposeUnqualified := true,
    columns := [{name := "a",type := ⟨.text,[]⟩},{name := "b",type := ⟨.int,[]⟩},
                {name := "c",type := ⟨.bool,[]⟩}]}
  let env := doc "{\"plpgsqlRowSource\":{\"function\":\"label_point\",\"candidates\":[]}}"
  return (← SeriesPlanning.check? p [] [t] env).decision

private def renamed := "CREATE FUNCTION graph(n int) RETURNS SETOF triple LANGUAGE plpgsql AS " ++
  "'BEGIN RETURN QUERY SELECT label_point(g.v::text), g.v, g.v > 0 " ++
  "FROM generate_series(-7,n) g(v) WHERE g.v % 3 = 0; END'"

#guard inspect renamed == some (.lookup "42883")
#guard inspect (renamed ++ " STRICT") == none
#guard inspect (renamed.replace "label_point" "other_mapper") == none
#guard inspect (renamed.replace "g.v % 3" "g.v % 0") == none
#guard inspect (renamed.replace "BEGIN" "BEGIN PERFORM 42;") == none

end SQLean.Tests.PLpgSQLSeriesPlanning
