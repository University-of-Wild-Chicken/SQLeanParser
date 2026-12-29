namespace SQLean.PostgresEncoding

/-- PostgreSQL 16.15 src/common/encnames.c, SHA-256 6951019ffacf4a502db3d7095d21823d8392a054d18291a158fa7dcf497b2fcf.
    Entries follow the PostgreSQL pg_enc enumeration. -/
def names : List (String × List String) := [
  ("SQL_ASCII",["sqlascii"]),
  ("EUC_JP",["eucjp"]),
  ("EUC_CN",["euccn"]),
  ("EUC_KR",["euckr"]),
  ("EUC_TW",["euctw"]),
  ("EUC_JIS_2004",["eucjis2004"]),
  ("UTF8",["unicode", "utf8"]),
  ("MULE_INTERNAL",["muleinternal"]),
  ("LATIN1",["iso88591", "latin1"]),
  ("LATIN2",["iso88592", "latin2"]),
  ("LATIN3",["iso88593", "latin3"]),
  ("LATIN4",["iso88594", "latin4"]),
  ("LATIN5",["iso88599", "latin5"]),
  ("LATIN6",["iso885910", "latin6"]),
  ("LATIN7",["iso885913", "latin7"]),
  ("LATIN8",["iso885914", "latin8"]),
  ("LATIN9",["iso885915", "latin9"]),
  ("LATIN10",["iso885916", "latin10"]),
  ("WIN1256",["win1256", "windows1256"]),
  ("WIN1258",["abc", "tcvn", "tcvn5712", "vscii", "win1258", "windows1258"]),
  ("WIN866",["alt", "win866", "windows866"]),
  ("WIN874",["win874", "windows874"]),
  ("KOI8R",["koi8", "koi8r"]),
  ("WIN1251",["win", "win1251", "windows1251"]),
  ("WIN1252",["win1252", "windows1252"]),
  ("ISO_8859_5",["iso88595"]),
  ("ISO_8859_6",["iso88596"]),
  ("ISO_8859_7",["iso88597"]),
  ("ISO_8859_8",["iso88598"]),
  ("WIN1250",["win1250", "windows1250"]),
  ("WIN1253",["win1253", "windows1253"]),
  ("WIN1254",["win1254", "windows1254"]),
  ("WIN1255",["win1255", "windows1255"]),
  ("WIN1257",["win1257", "windows1257"]),
  ("KOI8U",["koi8u"]),
  ("SJIS",["mskanji", "shiftjis", "sjis", "win932", "windows932"]),
  ("BIG5",["big5", "win950", "windows950"]),
  ("GBK",["gbk", "win936", "windows936"]),
  ("UHC",["uhc", "win949", "windows949"]),
  ("GB18030",["gb18030"]),
  ("JOHAB",["johab"]),
  ("SHIFT_JIS_2004",["shiftjis2004"])]

def resolve (input : String) : Option (Nat × String) := do
  guard (!input.isEmpty && input.utf8ByteSize < 64)
  let key := String.ofList (input.toList.filterMap fun c =>
    if c.toNat < 128 && c.isAlphanum then some c.toLower else none)
  let (n,(name,_)) ← names.zipIdx.findSome? fun (row,i) => if row.2.contains key then some (i,row) else none
  return (n,name)

/-- Built-in conversion procedure OIDs and their declared encoding pairs from
    PostgreSQL 16.15 pg_conversion.dat, SHA-256 4348c43eb17db024c5fa57b7dda3bb420948298c7b0deb27166873ef74dbda5d. -/
def builtinConversions : List (Nat × Nat × Nat) := [
  (4302, 22, 7), (4303, 7, 22), (4304, 25, 7), (4305, 7, 25), (4306, 23, 7),
  (4307, 7, 23), (4308, 20, 7), (4309, 7, 20), (4310, 22, 23), (4311, 23, 22),
  (4312, 22, 20), (4313, 20, 22), (4314, 20, 23), (4315, 23, 20), (4316, 25, 22),
  (4317, 22, 25), (4318, 25, 23), (4319, 23, 25), (4320, 25, 20), (4321, 20, 25),
  (4322, 2, 7), (4323, 7, 2), (4324, 1, 35), (4325, 35, 1), (4326, 1, 7),
  (4327, 35, 7), (4328, 7, 1), (4329, 7, 35), (4330, 3, 7), (4331, 7, 3),
  (4332, 4, 36), (4333, 36, 4), (4334, 4, 7), (4335, 36, 7), (4336, 7, 4),
  (4337, 7, 36), (4338, 9, 7), (4339, 7, 9), (4340, 29, 7), (4341, 7, 29),
  (4342, 9, 29), (4343, 29, 9), (4344, 8, 7), (4345, 7, 8), (4346, 10, 7),
  (4347, 7, 10), (4348, 11, 7), (4349, 7, 11), (4352, 36, 6), (4353, 6, 36),
  (4354, 6, 22), (4355, 22, 6), (4356, 6, 34), (4357, 34, 6), (4358, 6, 20),
  (4359, 20, 6), (4358, 6, 21), (4359, 21, 6), (4358, 6, 29), (4359, 29, 6),
  (4358, 6, 23), (4359, 23, 6), (4358, 6, 24), (4359, 24, 6), (4358, 6, 30),
  (4359, 30, 6), (4358, 6, 31), (4359, 31, 6), (4358, 6, 32), (4359, 32, 6),
  (4358, 6, 18), (4359, 18, 6), (4358, 6, 33), (4359, 33, 6), (4358, 6, 19),
  (4359, 19, 6), (4360, 2, 6), (4361, 6, 2), (4362, 1, 6), (4363, 6, 1),
  (4364, 3, 6), (4365, 6, 3), (4366, 4, 6), (4367, 6, 4), (4368, 39, 6),
  (4369, 6, 39), (4370, 37, 6), (4371, 6, 37), (4372, 6, 9), (4373, 9, 6),
  (4372, 6, 10), (4373, 10, 6), (4372, 6, 11), (4373, 11, 6), (4372, 6, 12),
  (4373, 12, 6), (4372, 6, 13), (4373, 13, 6), (4372, 6, 14), (4373, 14, 6),
  (4372, 6, 15), (4373, 15, 6), (4372, 6, 16), (4373, 16, 6), (4372, 6, 17),
  (4373, 17, 6), (4372, 6, 25), (4373, 25, 6), (4372, 6, 26), (4373, 26, 6),
  (4372, 6, 27), (4373, 27, 6), (4372, 6, 28), (4373, 28, 6), (4374, 8, 6),
  (4375, 6, 8), (4376, 40, 6), (4377, 6, 40), (4378, 35, 6), (4379, 6, 35),
  (4380, 38, 6), (4381, 6, 38), (4382, 5, 6), (4383, 6, 5), (4384, 41, 6),
  (4385, 6, 41), (4386, 5, 41), (4387, 41, 5)]

/-- PostgreSQL name inputs keep at most 63 bytes, ending at a UTF8 boundary. -/
def clipName (raw : String) : String := Id.run do
  if raw.utf8ByteSize < 64 then return raw
  let mut result := ""
  for c in raw.toList do
    if result.utf8ByteSize + c.utf8Size ≥ 64 then break
    result := result.push c
  return result

end SQLean.PostgresEncoding
