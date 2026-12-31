import SQLean.SuppliedCompositeCreation

namespace SQLean.Tests.SuppliedCompositeCreation
open Lean (Json toJson)

private def tables :=
  r#"[{"name":"int8_tbl","columns":[{"name":"q1","type":"bigint"},{"name":"q2","type":"bigint"}]},
      {"name":"items","schema":"public","exposeUnqualified":true,"columns":[{"name":"k","type":"int","nullable":false}]}]"#
private def bare := "{\"tables\":" ++ tables ++ "}"
private def closed := "{\"tables\":" ++ tables ++
  r#","routineRegistry":{"searchPath":["public"],"definitions":[]}}"#

private inductive Observation where
  | unparsed | held | created (report : Json)
  deriving BEq

private def observe (schema source : String) : Observation := Id.run do
  let .ok _ := Advanced.parse source | return .unparsed
  let some c := SQLean.SuppliedCompositeCreation.parsePostgreSQL? schema source | return .held
  return .created c.proof.report

private def field (name row typ : String) (dims : Nat) :=
  let id := fun (n : String) => Json.mkObj [("schema","public"),("name",toJson n)]
  Json.mkObj [("name",toJson name),("type",id typ),("rowType",id row),("dimensions",toJson dims),
    ("nullable",toJson true),("collation",.null)]

private def created (kind name : String) (temp : Bool) (fields : List Json) : Observation :=
  .created (Json.mkObj [("schema",toJson (if temp then "pg_temp" else "public")),("name",toJson name),
    ("kind",toJson kind),("temporary",toJson temp),("arrayName",toJson ("_" ++ name)),("fields",toJson fields)])

private def tmp := "create temp table t1 (f1 int8_tbl[]);"
private def typ := "create type nestedcomposite as (x int8_tbl);"
private def row := field "x" "int8_tbl" "int8_tbl" 0
private def arr := field "f1" "int8_tbl" "_int8_tbl" 1

#guard observe bare tmp == created "table" "t1" true [arr]
#guard observe closed tmp == created "table" "t1" true [arr]
#guard observe bare typ == created "composite" "nestedcomposite" false [row]
#guard observe closed typ == created "composite" "nestedcomposite" false [row]

-- Repeated brackets change attndims but use the same array type. A NOT NULL
-- source column does not constrain an attribute whose type is the whole row.
#guard observe bare "CREATE TYPE public.pair AS (x public.int8_tbl, y items[][])" ==
  created "composite" "pair" false [row,field "y" "items" "_items" 2]
#guard observe closed "CREATE TEMP TABLE pg_temp.t1(f1 public.int8_tbl[], y items[][][][][][])" ==
  created "table" "t1" true [arr,field "y" "items" "_items" 6]
#guard observe bare "CREATE TABLE public.t1(f1 public.int8_tbl[])" == created "table" "t1" false [arr]
#guard observe bare "CREATE TABLE t1(x int8_tbl)" == created "table" "t1" false [row]

-- A declaration cannot borrow a row from a different schema or from another
-- independent creation. An automatic array name is already occupied.
#guard observe bare "CREATE TYPE u AS (x elsewhere.int8_tbl)" == .held
#guard observe bare "CREATE TABLE u (x nestedcomposite[])" == .held
#guard observe bare "CREATE TYPE int8_tbl AS (x items)" == .held
#guard observe bare "CREATE TABLE _items (x int8_tbl[])" == .held
#guard observe bare "CREATE TYPE pg_class AS (x items)" == .held
#guard observe bare "CREATE TABLE t1(x int8_tbl, x items)" == .held
#guard observe bare "CREATE TABLE t1(ctid int8_tbl)" == .held
#guard observe bare "CREATE TYPE other.t1 AS (x int8_tbl)" == .held
#guard observe bare "CREATE TEMP TABLE public.t1(x int8_tbl)" == .held
#guard observe bare "CREATE TABLE t1(x int8_tbl, y int)" == .held
#guard observe bare "CREATE TABLE t1(x int8_tbl NOT NULL)" == .held
#guard observe bare "CREATE TABLE IF NOT EXISTS t1(x int8_tbl)" == .held
#guard observe bare "CREATE TABLE t1(x int8_tbl[2])" == .held
#guard observe bare "CREATE TABLE t1(x int8_tbl[][][][][][][])" == .held

#guard observe (bare.replace "\"items\"" "\"_int8_tbl\"") tmp == .held
#guard observe (bare.replace "\"public\"" "\"elsewhere\"") typ == .held
#guard observe (bare.replace "\"exposeUnqualified\":true" "\"exposeUnqualified\":false") tmp == .held
#guard observe (bare.replace "\"q1\"" "\"xmin\"") tmp == .held
#guard observe (bare.replace "\"q1\"" r#""q1","extra":true"#) typ == .held
#guard observe (closed.replace "\"public\"" "\"elsewhere\"") tmp == .held
#guard observe (closed.replace "[]" r#"["CREATE FUNCTION public.f() RETURNS int LANGUAGE sql AS 'SELECT 1'"]"#)
  typ == .held
#guard observe (bare.replace "\"tables\":" r#""tableNamespace":{},"tables":"#) typ == .held

-- A public table can have the same name as a serial abbreviation.
private def serialCase (alias : String) : Bool :=
  let schema := bare.replace "int8_tbl" alias
  observe schema ("CREATE TABLE t(x " ++ alias ++ ")") == .held &&
  observe schema ("CREATE TEMP TABLE t(x " ++ alias ++ "[])") == .held &&
  observe schema ("CREATE TABLE t(x public." ++ alias ++ "[])") ==
    created "table" "t" false [field "x" alias ("_" ++ alias) 1] &&
  observe schema ("CREATE TYPE t AS (x " ++ alias ++ ")") ==
    created "composite" "t" false [field "x" alias alias 0]

#guard ["serial","smallserial","bigserial","serial2","serial4","serial8"].all serialCase
end SQLean.Tests.SuppliedCompositeCreation
