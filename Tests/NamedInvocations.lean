import SQLean.PLpgSQL.RowCalls
import SQLean.PLpgSQL.ScalarCalls
import SQLean.PLpgSQL.CompositeReturn
import SQLean.PLpgSQL.DomainEntry
import SQLean.PLpgSQL.CompositeArgument
import SQLean.PLpgSQL.ScalarArgument

namespace Tests.NamedInvocations
open SQLean.PLpgSQL Lean
open BodyTransfer RowEntry

-- No match and an empty set have different FROM projections.
example : RowCalls.first 2 [] = [[Json.null,Json.null]] := rfl
example : RowCalls.first 2 [[Json.null, .str "a"], [.str "b", .str "c"]] = [[Json.null, .str "a"]] := rfl

example : (Descriptor.mk true (.limited 3)).run .assignment (.typed ⟨1,"é𐌀aç"⟩) =
    .error "22001" := rfl
example : (Descriptor.mk true (.limited 3)).run .explicitCast (.typed ⟨1,"é𐌀aç"⟩) =
    .ok [some ⟨1,"é𐌀a"⟩] := rfl
example : (Descriptor.mk false (.limited 3)).run .assignment (.typed ⟨1,"é𐌀a  "⟩) =
    .ok [some ⟨1,"é𐌀a"⟩] := rfl

-- The explicit both-null branch precedes the COALESCE expressions.
example : (Comparison.mk "input" false (some 0)).eq none none = some false := rfl
example : (Comparison.mk "input" false (some 0)).eq none (some 0) = some true := rfl
example : (Comparison.mk "input" false none).eq none (some 0) = none := rfl
example : ScalarCalls.suffixValue "suffix" none = none := rfl

private def afterComposite (src : String) : Option String := do
  let ⟨_, c⟩ ← CompositeReturn.certify? src
  return c.entry.issue.getD "00000"

-- A standalone composite supplies a descriptor for %ROWTYPE and RETURN.
-- Opening its pg_class entry as a table fails even with zero input rows.
#guard afterComposite ("CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS " ++
  "$$BEGIN RETURN (9, 'λ'::varchar); END;$$;") == some "00000"
#guard afterComposite ("CREATE FUNCTION read_pair() RETURNS SETOF pair_result LANGUAGE plpgsql AS " ++
  "$$DECLARE item pair_result%ROWTYPE; BEGIN FOR item IN SELECT * FROM pair_result LOOP " ++
  "RETURN NEXT item; END LOOP; RETURN; END;$$;") == some "42809"

-- The array name must fit too. Never borrow an unrelated result descriptor.
#guard afterComposite ("CREATE FUNCTION make_pair() RETURNS " ++ String.ofList (List.replicate 63 'x') ++
  " LANGUAGE plpgsql AS $$BEGIN RETURN (9, 'λ'::varchar); END;$$;") == none
#guard afterComposite ("CREATE FUNCTION read_pair() RETURNS SETOF pair_result LANGUAGE plpgsql AS " ++
  "$$DECLARE item record; BEGIN FOR item IN SELECT * FROM other_result LOOP " ++
  "RETURN NEXT item; END LOOP; RETURN; END;$$;") == none

-- PostgreSQL ends a line comment at CR even inside a decoded routine body.
private def commentRow (newline : String) : Option (List (List Lean.Json)) := do
  let ⟨_, c⟩ ← CompositeReturn.certify?
    ("CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS " ++
     "$$BEGIN RETURN ROW(1 -- note" ++ newline ++ " + 1\n, 'λ'::varchar); END;$$;")
  let .ok rows := c.entry.outcome | none
  return rows

#guard commentRow "\r" == some [[toJson 2, toJson "λ"]]
#guard commentRow "\r\n" == commentRow "\r"
#guard commentRow "\n" == commentRow "\r"
#guard commentRow " " == some [[toJson 1, toJson "λ"]]
#guard (SQLean.Advanced.parseSQLite "SELECT 1 -- note\r + 1\n").toOption ==
  (SQLean.Advanced.parseSQLite "SELECT 1").toOption
#guard (integerField? (.binary .add (.literal (.int 2147483646)) (.literal (.int 1)))).map
  Subtype.val == some 2147483647
#guard (integerField? (.binary .add (.literal (.int 2147483647)) (.literal (.int 1)))).isNone
#guard afterComposite ("CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS " ++
  "$$BEGIN RETURN ROW(2147483647 -- note\r + 1\n, 'λ'::varchar); END;$$;") == some "22003"
#guard afterComposite ("CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS " ++
  "$$BEGIN RETURN ROW(2147483648 + 1, 'λ'::varchar); END;$$;") == none
#guard commentRow "\u000c" == commentRow " "
#guard afterComposite ("CREATE FUNCTION make_pair() RETURNS pair_result LANGUAGE plpgsql AS " ++
  "$$BEGIN RETURN ROW(9\u000c, 'λ'::varchar); END;$$;") == some "00000"

-- Installations do not change the initial signature. Use a different
-- catalog to check the original declaration before calling the function.
private def namedDomain (name : String) (start : Nat := 4) (strict : String := "") :=
  s!"CREATE FUNCTION adjust(x {name}) RETURNS {name} AS $$DECLARE y {name} := {start}; BEGIN y := x - 5; RETURN y - 2; END$$ LANGUAGE plpgsql{strict};"

private def argumentDomain (source : String) : Option String := do
  let ⟨_,c⟩ ← DomainEntry.certify? source
  return c.plan.label

#guard argumentDomain (namedDomain "weight") == some "decrement"
#guard argumentDomain (namedDomain "weight" 2147483648) == none
#guard argumentDomain (namedDomain "weight" 4 " STRICT") == none
#guard ["_reserved", "pg_new", "adjust", "int4", "sum", String.ofList (List.replicate 63 'x')].all
  (fun n => (argumentDomain (namedDomain n)).isNone)
#guard argumentDomain "CREATE FUNCTION copy_value(text) RETURNS new_text AS $$BEGIN RETURN $1::new_text; END$$ LANGUAGE plpgsql VOLATILE;" == some "text-cast"
#guard argumentDomain "CREATE FUNCTION eqs(t_vector,t_vector) RETURNS boolean AS $$BEGIN RETURN array_eq($1,$2); END$$ LANGUAGE plpgsql;" == some "array-equality"

example : DomainCalls.positiveRun false [] (some 4) (some (-2147483641)) (some (5,2)) =
    .ok (some (-2147483648)) :=
  (DomainEntry.positiveExact _ _ _ (by intro v h; cases h; decide) _).mpr rfl

example : DomainCalls.positiveRun false [] (some 4) (some (-2147483642)) (some (5,2)) =
    .error "22003" := by rfl

private def rate (column : String) :=
  s!"CREATE FUNCTION rate(s measurement) RETURNS int4 AS $$BEGIN IF s IS NULL THEN RETURN NULL; ELSE RETURN s.distance / s.{column}; END IF; END$$ LANGUAGE plpgsql;"

#guard (CompositeArgument.certify? (rate "duration")).isSome
#guard (CompositeArgument.certify? (rate "distance")).isNone
#guard (CompositeArgument.certify? (rate "ctid")).isNone

private def compareNamed (fn : String) :=
  s!"CREATE FUNCTION different(token_a,token_a) RETURNS bool AS $$BEGIN RETURN NOT {fn}($1,$2); END$$ LANGUAGE plpgsql IMMUTABLE;"

#guard (ScalarArgument.certify? (compareNamed "same_token")).isSome
#guard (ScalarArgument.certify? (compareNamed "different")).isNone
#guard (ScalarArgument.certify? (compareNamed "int4eq")).isNone
#guard (ScalarArgument.certify? "CREATE FUNCTION paint(hue) RETURNS text AS $$BEGIN RETURN $1::text || 'λ'; END$$ LANGUAGE plpgsql;").isSome
#guard (ScalarArgument.certify? "CREATE FUNCTION keep(x new_value) RETURNS new_value AS $$BEGIN RETURN x; END$$ LANGUAGE plpgsql;").isSome

end Tests.NamedInvocations
