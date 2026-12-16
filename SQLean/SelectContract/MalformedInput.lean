namespace SQLean.SelectContract.MalformedInput

/-- Not a decimal, exponent, infinity or NaN. This condition alone does
not refute datetime input because its lexer can skip underscores. -/
def malformedInput (s : String) : Bool := Id.run do
  let [word,suffix] := s.splitOn "_" | return false
  return !word.isEmpty && !suffix.isEmpty && word.toList.all Char.isAlpha &&
    suffix.toList.all Char.isDigit && s.length ≤ 48

/-- Date/time analysis tokenizes an ASCII word separately. Restrict the
word length below PostgreSQL's ten-byte token truncation and exclude the
matching lengths from PostgreSQL 16.15 datetktbl, deltatktbl, Default
timezone abbreviations and stock standalone zone names. For example
"year_5" can be valid interval input. -/
def unknownTemporalWord (s : String) : Bool :=
  let word := (s.takeWhile Char.isAlpha).toString.toLower
  5 ≤ word.length && word.length ≤ 9 &&
    !["acsst", "acwst", "aesst", "allballs", "almst", "anast", "april",
    "august", "awsst", "azost", "centuries", "century", "cetdst", "chadt",
    "chast", "decade", "decades", "december", "easst", "eetdst", "egypt",
    "epoch", "factory", "february", "friday", "hongkong", "hours", "iceland",
    "infinity", "irkst", "isodow", "isoyear", "israel", "jamaica", "january",
    "japan", "julian", "krast", "libya", "localtime", "magst", "march",
    "metdst", "millennia", "minute", "minutes", "monday", "month", "months",
    "msecond", "mseconds", "msecs", "navajo", "november", "novst", "october",
    "omsst", "petst", "poland", "portugal", "quarter", "saturday", "second",
    "seconds", "september", "singapore", "sunday", "thurs", "thursday", "timezone",
    "today", "tomorrow", "tuesday", "turkey", "ulast", "universal", "usecond",
    "useconds", "usecs", "vlast", "wednesday", "weeks", "wetdst", "yakst",
    "years", "yekst", "yesterday"].contains word

end SQLean.SelectContract.MalformedInput
