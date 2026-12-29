import SQLean.PLpgSQL.PolymorphicConstruction

namespace SQLean.Tests.PLPolymorphicConstruction
open Advanced RoutineContract PLpgSQL.PolymorphicConstruction

private def accepted (sql : String) : Bool := Id.run do
  let .ok (.routine r) := Advanced.parse ("CREATE FUNCTION f" ++ sql ++ " LANGUAGE plpgsql") | return false
  return (certify r).isSome

private def direct (args result expr : String) (attrs := "") : Bool :=
  accepted ("(" ++ args ++ ") RETURNS " ++ result ++ " " ++ attrs ++
    " AS $$ BEGIN RETURN " ++ expr ++ "; END $$")

#guard direct "x anyrange" "anymultirange" "multirange(x)"
#guard !direct "r anycompatiblerange" "anycompatiblemultirange" "pg_catalog.multirange(r)"
#guard direct "v anynonarray" "anyarray" "array_fill(v,ARRAY[3])"
#guard direct "anyrange" "anyarray" "ARRAY[lower($1),upper($1)]"
#guard direct "a anycompatible, b anycompatible" "anycompatiblearray" "ARRAY[b,a,b]"
#guard direct "a anyelement" "anyarray" "ARRAY[a]" "STRICT"
#guard direct "v anyenum" "text" "v::text || '!'"
#guard accepted "(x anyelement, OUT a anyelement, OUT b anyarray) AS $$ BEGIN a := x; b := array[a,a]; END $$"
#guard accepted "(x anycompatiblerange, OUT a anycompatible, OUT b anycompatiblearray) AS $$ BEGIN a := lower(x); b := array[a,upper(x)]; RETURN; END $$"

-- These are not arrays built from the selected scalar family.
#guard !direct "x anyarray" "anyarray" "ARRAY[x[1]]"
#guard !direct "x anyarray" "anyarray" "array_fill(x[1],ARRAY[4])"
#guard !direct "x anyarray, y anyelement" "anyarray" "y || x"
#guard !direct "x anyelement, y anycompatible" "anyarray" "ARRAY[x,y]"
#guard !direct "x anyelement" "anyarray" "ARRAY[x+1]"
#guard !direct "x anyrange" "anyarray" "ARRAY[public.lower(x)]"
#guard !direct "x anyrange" "anymultirange" "public.multirange(x)"
#guard !direct "x anyelement" "text" "x::text || '!'"
#guard !accepted "(x anyelement, OUT a anyelement, OUT b anyarray) AS $$ BEGIN a := b; b := array[a,a]; END $$"
#guard !accepted "(x anyelement, OUT a anyelement, OUT b anyarray) AS $$ BEGIN b := array[a,a]; a := x; END $$"

open ContainerBody

private def clipped : Span Int := ⟨none,some ⟨5,true⟩⟩

#guard endpoint false (some (some clipped)) == none
#guard endpoint true (some (some clipped)) == some 5
#guard endpoint false (some (none : Interval Int)) == none
#guard ((none : Option (Interval Int)).map Option.toList).isNone
#guard (some (none : Interval Int)).map (fun r => r.toList.length) == some 0
#guard (some (some clipped)).map (fun r => r.toList.length) == some 1

end SQLean.Tests.PLPolymorphicConstruction
