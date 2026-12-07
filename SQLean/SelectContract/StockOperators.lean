import SQLean.SelectContract.ScalarSignatures

/-! PostgreSQL 16.15 pg_catalog.pg_operator entries with concrete argument and
result identities represented by this scalar profile. Entries are ordered by
operator name and catalog OID within each name. Exact matching cannot select an
unrepresented competing identity. Polymorphic and coercion-dependent lookup
require further rules. -/
namespace SQLean.SelectContract

/-- All operator names present in the stock pg_catalog namespace. -/
def stockOperatorNames : List String := [
  "!!", "!~", "!~*", "!~~", "!~~*", "#", "##", "#-", "#>",
  "#>>", "%", "&", "&&", "&<", "&<|", "&>", "*", "*<",
  "*<=", "*<>", "*=", "*>", "*>=", "+", "-", "->", "->>",
  "-|-", "/", "<", "<->", "<<", "<<=", "<<|", "<=", "<>",
  "<@", "<^", "=", ">", ">=", ">>", ">>=", ">^", "?",
  "?#", "?&", "?-", "?-|", "?|", "?||", "@", "@-@", "@>",
  "@?", "@@", "@@@", "^", "^@", "|", "|&>", "|/", "|>>",
  "||", "||/", "~", "~*", "~<=~", "~<~", "~=", "~>=~", "~>~",
  "~~", "~~*"]

def exactOperatorCatalog : String → List FunctionOverload
  | "!~" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩]
  | "!~*" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩]
  | "!~~" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩]
  | "!~~*" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩]
  | "#" => [
      ⟨[.catalogAtom .path], .int32⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .catalogAtom .box⟩,
      ⟨[.catalogAtom .polygon], .int32⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .catalogAtom .point⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .catalogAtom .point⟩,
      ⟨[.bit [], .bit []], .bit []⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.int64, .int64], .int64⟩]
  | "##" => [
      ⟨[.catalogAtom .point, .catalogAtom .line], .catalogAtom .point⟩,
      ⟨[.catalogAtom .point, .catalogAtom .lseg], .catalogAtom .point⟩,
      ⟨[.catalogAtom .point, .catalogAtom .box], .catalogAtom .point⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .box], .catalogAtom .point⟩,
      ⟨[.catalogAtom .line, .catalogAtom .lseg], .catalogAtom .point⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .catalogAtom .point⟩]
  | "%" => [
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩]
  | "&" => [
      ⟨[.bit [], .bit []], .bit []⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .catalogAtom .inet⟩]
  | "&&" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩]
  | "&<" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩]
  | "&<|" => [
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩]
  | "&>" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩]
  | "*" => [
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.smallInt, .int32], .int32⟩,
      ⟨[.int32, .smallInt], .int32⟩,
      ⟨[.real, .real], .real⟩,
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.int64, .int32], .int64⟩,
      ⟨[.int32, .int64], .int64⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .catalogAtom .point⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .catalogAtom .path⟩,
      ⟨[.catalogAtom .box, .catalogAtom .point], .catalogAtom .box⟩,
      ⟨[.int64, .smallInt], .int64⟩,
      ⟨[.smallInt, .int64], .int64⟩,
      ⟨[.real, .doublePrecision], .doublePrecision⟩,
      ⟨[.doublePrecision, .real], .doublePrecision⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .catalogAtom .circle⟩,
      ⟨[.interval [], .doublePrecision], .interval []⟩,
      ⟨[.doublePrecision, .interval []], .interval []⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩]
  | "+" => [
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.smallInt, .int32], .int32⟩,
      ⟨[.int32, .smallInt], .int32⟩,
      ⟨[.real, .real], .real⟩,
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.int64, .int32], .int64⟩,
      ⟨[.int32, .int64], .int64⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .catalogAtom .point⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .catalogAtom .path⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .catalogAtom .path⟩,
      ⟨[.catalogAtom .box, .catalogAtom .point], .catalogAtom .box⟩,
      ⟨[.int64, .smallInt], .int64⟩,
      ⟨[.smallInt, .int64], .int64⟩,
      ⟨[.date, .interval []], .timestamp []⟩,
      ⟨[.date, .int32], .date⟩,
      ⟨[.real, .doublePrecision], .doublePrecision⟩,
      ⟨[.doublePrecision, .real], .doublePrecision⟩,
      ⟨[.timestampTZ [], .interval []], .timestampTZ []⟩,
      ⟨[.interval [], .interval []], .interval []⟩,
      ⟨[.date, .time []], .timestamp []⟩,
      ⟨[.date, .timeTZ []], .timestampTZ []⟩,
      ⟨[.time [], .date], .timestamp []⟩,
      ⟨[.timeTZ [], .date], .timestampTZ []⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .catalogAtom .circle⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩,
      ⟨[.time [], .interval []], .time []⟩,
      ⟨[.timeTZ [], .interval []], .timeTZ []⟩,
      ⟨[.interval [], .time []], .time []⟩,
      ⟨[.int64], .int64⟩,
      ⟨[.smallInt], .smallInt⟩,
      ⟨[.int32], .int32⟩,
      ⟨[.real], .real⟩,
      ⟨[.doublePrecision], .doublePrecision⟩,
      ⟨[.numeric []], .numeric []⟩,
      ⟨[.timestamp [], .interval []], .timestamp []⟩,
      ⟨[.interval [], .date], .timestamp []⟩,
      ⟨[.interval [], .timeTZ []], .timeTZ []⟩,
      ⟨[.interval [], .timestamp []], .timestamp []⟩,
      ⟨[.interval [], .timestampTZ []], .timestampTZ []⟩,
      ⟨[.int32, .date], .date⟩,
      ⟨[.catalogAtom .inet, .int64], .catalogAtom .inet⟩,
      ⟨[.int64, .catalogAtom .inet], .catalogAtom .inet⟩]
  | "-" => [
      ⟨[.int64], .int64⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.smallInt, .int32], .int32⟩,
      ⟨[.int32, .smallInt], .int32⟩,
      ⟨[.int32], .int32⟩,
      ⟨[.smallInt], .smallInt⟩,
      ⟨[.real], .real⟩,
      ⟨[.doublePrecision], .doublePrecision⟩,
      ⟨[.real, .real], .real⟩,
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.int64, .int32], .int64⟩,
      ⟨[.int32, .int64], .int64⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .catalogAtom .point⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .catalogAtom .path⟩,
      ⟨[.catalogAtom .box, .catalogAtom .point], .catalogAtom .box⟩,
      ⟨[.int64, .smallInt], .int64⟩,
      ⟨[.smallInt, .int64], .int64⟩,
      ⟨[.date, .interval []], .timestamp []⟩,
      ⟨[.date, .date], .int32⟩,
      ⟨[.date, .int32], .date⟩,
      ⟨[.real, .doublePrecision], .doublePrecision⟩,
      ⟨[.doublePrecision, .real], .doublePrecision⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .interval []⟩,
      ⟨[.timestampTZ [], .interval []], .timestampTZ []⟩,
      ⟨[.interval []], .interval []⟩,
      ⟨[.interval [], .interval []], .interval []⟩,
      ⟨[.time [], .time []], .interval []⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .catalogAtom .circle⟩,
      ⟨[.numeric []], .numeric []⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩,
      ⟨[.time [], .interval []], .time []⟩,
      ⟨[.timeTZ [], .interval []], .timeTZ []⟩,
      ⟨[.timestamp [], .timestamp []], .interval []⟩,
      ⟨[.timestamp [], .interval []], .timestamp []⟩,
      ⟨[.catalogAtom .inet, .int64], .catalogAtom .inet⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .int64⟩,
      ⟨[.jsonb, .text], .jsonb⟩,
      ⟨[.jsonb, .int32], .jsonb⟩]
  | "->" => [
      ⟨[.jsonb, .text], .jsonb⟩,
      ⟨[.jsonb, .int32], .jsonb⟩,
      ⟨[.json, .text], .json⟩,
      ⟨[.json, .int32], .json⟩]
  | "->>" => [
      ⟨[.jsonb, .text], .text⟩,
      ⟨[.jsonb, .int32], .text⟩,
      ⟨[.json, .text], .text⟩,
      ⟨[.json, .int32], .text⟩]
  | "/" => [
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.smallInt, .int32], .int32⟩,
      ⟨[.int32, .smallInt], .int32⟩,
      ⟨[.real, .real], .real⟩,
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.int64, .int32], .int64⟩,
      ⟨[.int32, .int64], .int64⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .catalogAtom .point⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .catalogAtom .path⟩,
      ⟨[.catalogAtom .box, .catalogAtom .point], .catalogAtom .box⟩,
      ⟨[.int64, .smallInt], .int64⟩,
      ⟨[.smallInt, .int64], .int64⟩,
      ⟨[.real, .doublePrecision], .doublePrecision⟩,
      ⟨[.doublePrecision, .real], .doublePrecision⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .catalogAtom .circle⟩,
      ⟨[.interval [], .doublePrecision], .interval []⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩]
  | "<" => [
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | "<->" => [
      ⟨[.catalogAtom .point, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .box, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .line], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .lseg], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .box], .doublePrecision⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .line], .doublePrecision⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .box], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .path], .doublePrecision⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .doublePrecision⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .doublePrecision⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .doublePrecision⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .doublePrecision⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .doublePrecision⟩,
      ⟨[.catalogAtom .line, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .line, .catalogAtom .lseg], .doublePrecision⟩,
      ⟨[.catalogAtom .box, .catalogAtom .lseg], .doublePrecision⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .circle], .doublePrecision⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .circle], .doublePrecision⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .polygon], .doublePrecision⟩,
      ⟨[.catalogAtom .point, .catalogAtom .polygon], .doublePrecision⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .point], .doublePrecision⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .doublePrecision⟩]
  | "<<" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.bit [], .int32], .bit []⟩,
      ⟨[.smallInt, .int32], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.int64, .int32], .int64⟩]
  | "<<=" => [
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩]
  | "<<|" => [
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩]
  | "<=" => [
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | "<>" => [
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩,
      ⟨[.catalogAtom .xid, .catalogAtom .xid], .bool⟩,
      ⟨[.catalogAtom .xid, .int32], .bool⟩]
  | "<@" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .path], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .line], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .line], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .box], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | "<^" => [
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩]
  | "=" => [
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.catalogAtom .xid, .catalogAtom .xid], .bool⟩,
      ⟨[.catalogAtom .xid, .int32], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | ">" => [
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | ">=" => [
      ⟨[.int32, .int64], .bool⟩,
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .name], .bool⟩,
      ⟨[.int64, .int64], .bool⟩,
      ⟨[.int64, .int32], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.smallInt, .smallInt], .bool⟩,
      ⟨[.int32, .int32], .bool⟩,
      ⟨[.smallInt, .int32], .bool⟩,
      ⟨[.int32, .smallInt], .bool⟩,
      ⟨[.catalogAtom .oid, .catalogAtom .oid], .bool⟩,
      ⟨[.real, .real], .bool⟩,
      ⟨[.name, .name], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.doublePrecision, .doublePrecision], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.char [], .char []], .bool⟩,
      ⟨[.date, .date], .bool⟩,
      ⟨[.time [], .time []], .bool⟩,
      ⟨[.real, .doublePrecision], .bool⟩,
      ⟨[.doublePrecision, .real], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.timestampTZ [], .timestampTZ []], .bool⟩,
      ⟨[.interval [], .interval []], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.timeTZ [], .timeTZ []], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.bool, .bool], .bool⟩,
      ⟨[.numeric [], .numeric []], .bool⟩,
      ⟨[.bit [], .bit []], .bool⟩,
      ⟨[.varbit [], .varbit []], .bool⟩,
      ⟨[.smallInt, .int64], .bool⟩,
      ⟨[.int64, .smallInt], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩,
      ⟨[.timestamp [], .timestamp []], .bool⟩,
      ⟨[.date, .timestamp []], .bool⟩,
      ⟨[.date, .timestampTZ []], .bool⟩,
      ⟨[.timestamp [], .date], .bool⟩,
      ⟨[.timestampTZ [], .date], .bool⟩,
      ⟨[.timestamp [], .timestampTZ []], .bool⟩,
      ⟨[.timestampTZ [], .timestamp []], .bool⟩,
      ⟨[.catalogAtom .tid, .catalogAtom .tid], .bool⟩,
      ⟨[.uuid, .uuid], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | ">>" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.bit [], .int32], .bit []⟩,
      ⟨[.smallInt, .int32], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.int64, .int32], .int64⟩]
  | ">>=" => [
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .bool⟩]
  | ">^" => [
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩]
  | "?" => [
      ⟨[.jsonb, .text], .bool⟩]
  | "?#" => [
      ⟨[.catalogAtom .path, .catalogAtom .path], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .line], .bool⟩,
      ⟨[.catalogAtom .lseg, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .line, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .bool⟩]
  | "?-" => [
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .line], .bool⟩]
  | "?-|" => [
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .bool⟩]
  | "?|" => [
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .line], .bool⟩]
  | "?||" => [
      ⟨[.catalogAtom .lseg, .catalogAtom .lseg], .bool⟩,
      ⟨[.catalogAtom .line, .catalogAtom .line], .bool⟩]
  | "@" => [
      ⟨[.int64], .int64⟩,
      ⟨[.real], .real⟩,
      ⟨[.doublePrecision], .doublePrecision⟩,
      ⟨[.smallInt], .smallInt⟩,
      ⟨[.int32], .int32⟩,
      ⟨[.numeric []], .numeric []⟩]
  | "@-@" => [
      ⟨[.catalogAtom .path], .doublePrecision⟩,
      ⟨[.catalogAtom .lseg], .doublePrecision⟩]
  | "@>" => [
      ⟨[.catalogAtom .box, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .path, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.jsonb, .jsonb], .bool⟩]
  | "@@" => [
      ⟨[.catalogAtom .box], .catalogAtom .point⟩,
      ⟨[.catalogAtom .lseg], .catalogAtom .point⟩,
      ⟨[.catalogAtom .polygon], .catalogAtom .point⟩,
      ⟨[.catalogAtom .circle], .catalogAtom .point⟩,
      ⟨[.text, .text], .bool⟩]
  | "^" => [
      ⟨[.doublePrecision, .doublePrecision], .doublePrecision⟩,
      ⟨[.numeric [], .numeric []], .numeric []⟩]
  | "^@" => [
      ⟨[.text, .text], .bool⟩]
  | "|" => [
      ⟨[.bit [], .bit []], .bit []⟩,
      ⟨[.smallInt, .smallInt], .smallInt⟩,
      ⟨[.int32, .int32], .int32⟩,
      ⟨[.int64, .int64], .int64⟩,
      ⟨[.catalogAtom .inet, .catalogAtom .inet], .catalogAtom .inet⟩]
  | "|&>" => [
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩]
  | "|/" => [
      ⟨[.doublePrecision], .doublePrecision⟩]
  | "|>>" => [
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩]
  | "||" => [
      ⟨[.text, .text], .text⟩,
      ⟨[.varbit [], .varbit []], .varbit []⟩,
      ⟨[.bytea, .bytea], .bytea⟩,
      ⟨[.jsonb, .jsonb], .jsonb⟩]
  | "||/" => [
      ⟨[.doublePrecision], .doublePrecision⟩]
  | "~" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩,
      ⟨[.bit []], .bit []⟩,
      ⟨[.smallInt], .smallInt⟩,
      ⟨[.int32], .int32⟩,
      ⟨[.int64], .int64⟩,
      ⟨[.catalogAtom .inet], .catalogAtom .inet⟩]
  | "~*" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩]
  | "~<=~" => [
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .char []], .bool⟩]
  | "~<~" => [
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .char []], .bool⟩]
  | "~=" => [
      ⟨[.catalogAtom .polygon, .catalogAtom .polygon], .bool⟩,
      ⟨[.catalogAtom .box, .catalogAtom .box], .bool⟩,
      ⟨[.catalogAtom .point, .catalogAtom .point], .bool⟩,
      ⟨[.catalogAtom .circle, .catalogAtom .circle], .bool⟩]
  | "~>=~" => [
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .char []], .bool⟩]
  | "~>~" => [
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .char []], .bool⟩]
  | "~~" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩,
      ⟨[.bytea, .bytea], .bool⟩]
  | "~~*" => [
      ⟨[.name, .text], .bool⟩,
      ⟨[.text, .text], .bool⟩,
      ⟨[.char [], .text], .bool⟩]
  | _ => []

end SQLean.SelectContract
