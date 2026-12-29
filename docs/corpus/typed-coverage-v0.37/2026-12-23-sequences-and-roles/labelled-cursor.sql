CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$ <<src>> DECLARE select CURSOR FOR VALUES (10); n int; BEGIN OPEN select; FETCH src.select INTO n; CLOSE select; RETURN n; END src $$;
