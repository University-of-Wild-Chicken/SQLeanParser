import SQLean.AdvancedParser
import SQLean.InitialCatalog.GroupedInputs

namespace SQLean.Tests.GroupedInputs
open InitialCatalog.GroupedInputs

private def resolve (sql : String) : String × List (String × Nat) := Id.run do
  let .ok (.query q) := Advanced.parse sql | return ("parse",[])
  let some result := evaluate q | return ("outside",[])
  match result with
  | .error state => return (state,[])
  | .ok fields => return ("00000",fields)

-- Every registered output must survive the descriptor round-trip.
#guard [SelectContract.ScalarType.array .smallInt,.array .int32,.array .doublePrecision,
    .catalogAtom .circle,.int32,.text,.bool,.numeric [6,3],.varchar [32]].mapM oid? ==
  some [1005,1007,1022,718,23,25,16,1700,1043]
#guard descriptor? [⟨"a",⟨.text,true⟩,none⟩,⟨"b",⟨.catalogAtom .money,true⟩,none⟩] == none

-- Unknown literals are resolved according to the stock aggregate overloads.
#guard resolve "SELECT MIN(NULL) AS lo, MAX('é') AS hi" == ("00000",[("lo",25),("hi",25)])
#guard resolve "SELECT MAX(DISTINCT 'z')" == ("00000",[("max",25)])
#guard resolve "SELECT AVG(NULL)" == ("42725",[])
#guard resolve "SELECT AVG(DISTINCT NULL) AS v" == ("42725",[])
#guard resolve "SELECT SUM(NULL)" == ("42725",[])
#guard resolve "SELECT AVG(NULL::integer)" == ("outside",[])
#guard resolve "SELECT AVG(NULL) FROM missing_table" == ("outside",[])
#guard resolve "SELECT AVG(NULL) WHERE missing" == ("outside",[])
#guard resolve "SELECT MIN(MAX(NULL))" == ("outside",[])
#guard resolve "SELECT AVG('1/2'::pg_lsn)" == ("42883",[])
#guard resolve "SELECT MIN('bool'::regtype)" == ("00000",[("min",26)])

-- Ordinals select the original target, even when an alias is present.
#guard resolve "select sum(a) as total, b as label, every(a>1) as test from (values (2,'x')) s(a,b) group by 2"
  == ("00000",[("total",20),("label",25),("test",16)])
#guard resolve "select sum(a) as total, b as label, every(a>1) as test from (values (2,'x')) s(a,b) group by 3"
  == ("42803",[])
#guard resolve "select a%3, b, every(a>2) from (values (2,'f')) s(a,b) group by b,1"
  == ("00000",[("?column?",23),("b",25),("every",16)])
#guard resolve "select a%3, b, every(a>2) from (values (2,'f')) s(a,b) group by b,3" == ("42803",[])
#guard resolve "select s.i,every(i>0) from (values (1)) s(i) group by i"
  == ("00000",[("i",23),("every",16)])
#guard resolve "select i%2,every(i>0) from (values (1)) s(i) group by s.i%2"
  == ("00000",[("?column?",23),("every",16)])
#guard resolve "select a, bool_and(a<0) from (values (1)) s(a) group by a%2" == ("42803",[])
#guard resolve "select unnest(array_agg(a)) from (values (2)) src(a) group by 1" == ("42803",[])
#guard resolve "select coalesce(bool_or(a>0),null) from (values (2)) src(a)"
  == ("00000",[("coalesce",16)])

-- A target's failed signature or input conversion precedes grouping checks.
#guard resolve "select i, bool_or(i) from (values (1)) s(i) group by i" == ("42883",[])
#guard resolve "select i, min(b) from (values (1,true)) s(i,b) group by 2" == ("42883",[])
#guard resolve "select i, length(sum(j)) from (values (2,'x')) s(i,j) group by 1" == ("42883",[])
#guard resolve "select length(array_agg(a)) from (values (2)) src(a) group by 1" == ("42883",[])
#guard resolve "select 'wrong'||array_agg(a) from (values (2)) src(a) group by 1" == ("22P02",[])
#guard resolve "select a, sum(json_agg(a)) from (values (1)) s(a) group by a" == ("42883",[])
#guard resolve "select i, length(array_agg(i)), sum(count(*)) from (values (1)) s(i) group by 1"
  == ("42883",[])
#guard resolve "select i, sum(count(*)), length(array_agg(i)) from (values (1)) s(i) group by 1"
  == ("42803",[])

-- Hypothetical rank arguments use the sort key's type.
#guard resolve "select i, rank(1::bigint) within group(order by i), bool_and(i<0) from (values (1)) s(i) group by 1"
  == ("00000",[("i",23),("rank",20),("bool_and",16)])
#guard resolve "select rank('0') within group(order by k) from (values (NULL::regtype)) dt(k)"
  == ("00000",[("rank",20)])
#guard resolve "select rank('z') within group(order by k) from (values (NULL::regtype)) dt(k)"
  == ("42704",[])
#guard resolve "select rank('0') within group(order by k) from (values (NULL::date)) dt(k)"
  == ("22008",[])
#guard resolve "select rank(2::bigint) within group(order by k desc) from (values (NULL::money)) dt(k)"
  == ("XX000",[])

end SQLean.Tests.GroupedInputs
