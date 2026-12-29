import SQLean.PLpgSQL.RowArray
import SQLean.PLpgSQL.RowDynamic

namespace SQLean.Tests.PLRowVariables
open Advanced PLpgSQL

section
open RowArray

private def p : Plan := ⟨"payload","row_data","parts",4,["red","blue"],1,"green"⟩
private def t : Descriptor := ⟨18001,18000,"pg_temp_3","r","t",[("id",23),("parts",1009)]⟩
private def fn (plan : Plan) : Routine :=
  {schema := none,name := "change_color",arguments := [],result := .scalar ⟨.array .text,[]⟩,
   body := .plpgsql plan.body}

#guard (certify (fn p)).isSome
#guard (certify (fn {p with index := 129})).isNone
#guard (certify (fn {p with localName := "found"})).isNone
#guard (certify (fn {p with typeName := "text"})).isNone
#guard (certify (fn {p with input := ["a","NULL"]})).isNone
#guard words? "{one,two}" == some ["one","two"]
#guard (words? "{one,null}").isNone
#guard (words? "{one,,two}").isNone
#guard (words? "{one, two}").isNone
#guard (words? "{}").isNone
#guard (words? "{{nested}}").isNone
#guard write ["a","b"] 0 "c" == [some "c",some "a",some "b"]
#guard write ["a","b"] 1 "c" == [some "c",some "b"]
#guard write ["a","b"] 2 "c" == [some "a",some "c"]
#guard write ["a","b"] 3 "c" == [some "a",some "b",some "c"]
#guard write ["a","b"] 5 "c" == [some "a",some "b",none,none,some "c"]
#guard valid t
#guard !valid {t with schema := "pg_temp_03"}
#guard !valid {t with persistence := "p"}
#guard !valid {t with fields := [("parts",23),("parts",1009)]}
#guard evaluate p none == some (.failure "type" "42704")
#guard evaluate p (some t) == some (.assigned 1 [some "green",some "blue"])
#guard evaluate {p with field := "absent"} (some t) == some (.failure "field" "42703")
#guard evaluate p (some {t with fields := [("id",23)]}) == some (.failure "arity" "42846")
#guard evaluate p (some {t with fields := [("id",23),("parts",1007)]}) == some (.failure "input" "22P02")
#guard (evaluate {p with field := "id"} (some t)).isNone
end

section
open RowDynamic

private def table : Descriptor := ⟨"pairs",17001,17002,"r",[("x",23),("y",23)]⟩
private def result : Descriptor := ⟨"out_pair",17003,17004,"c",[("x",23),("y",23)]⟩
private def input : CatalogInput := ⟨true,some table,some result,[],[]⟩

#guard failure? ⟨{input with relation := none,output := none},none⟩ == some .rowType
#guard failure? ⟨{input with output := none},none⟩ == some .outputType
#guard failure? ⟨input,none⟩ == some .nullCommand
#guard failure? ⟨input,some "pairs"⟩ == none
#guard bounded (some (-2147483648)) && bounded (some 2147483647)
#guard !bounded (some (-2147483649)) && !bounded (some 2147483648)
#guard values (BodyDynamic.cells (row (some 0,none))) == [some 0,none]
#guard matchesType table "pairs" "r" [("x",23),("y",23)]
#guard !matchesType table "pairs" "r" [("y",23),("x",23)]
#guard !matchesType result "out_pair" "r" [("x",23),("y",23)]
#guard !matchesType result "out_pair" "c" [("x",23),("y",20)]

private def insert :=
  Advanced.Expr.concat (.concat (.literal (.text "insert into ")) (.parameter (.numbered 1)))
    (.literal (.text " values(3,4)"))

#guard RuntimeSQL.command "pairs" insert == some (BodyDynamic.insertCommand "pairs" ⟨3,4⟩)
#guard (RuntimeSQL.command "public.pairs" insert).isNone
#guard (RuntimeSQL.command "pairs other" insert).isNone
end

end SQLean.Tests.PLRowVariables
