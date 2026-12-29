import SQLean.SelectContract.LiteralInput
import SQLean.InitialCatalog.SearchNames

namespace SQLean.Tests.RangeLiteral
open SelectContract.LiteralInput

-- Syntax, input conversion, bound ordering, and discrete canonicalization.
#guard classify (.catalogAtom .int4range) "[2147483648,3)tail" == .refused "22P02"
#guard classify (.catalogAtom .int4range) "[2147483648,x)" == .refused "22003"
#guard classify (.catalogAtom .int4range) "[x,2147483648)" == .refused "22P02"
#guard classify (.catalogAtom .int4range) "[-2147483648,2147483647]" == .refused "22003"
#guard classify (.catalogAtom .int4range) "(2147483647,2147483647]" == .accepted
#guard classify (.catalogAtom .int4range) "(2147483647,3]" == .refused "22000"
#guard classify (.catalogAtom .int8range) "[,9223372036854775807)" == .accepted
#guard classify (.catalogAtom .int8range) "(9223372036854775807,)" == .refused "22003"
#guard classify (.catalogAtom .int4range) "(\"\",)" == .refused "22P02"
#guard classify (.catalogAtom .int4range) "[\"1\"2,1\\3]" == .accepted
#guard classify (.catalogAtom .int4multirange) "{,}" == .refused "22P02"
#guard classify (.catalogAtom .int4multirange) "{ [2,1] junk}" == .refused "22000"
#guard classify (.catalogAtom .int4multirange) "{ [1,2], empty, }" == .refused "22P02"
#guard classify (.catalogAtom .int4multirange) "{[1,2\\ ]}" == .refused "22P02"
#guard classify (.catalogAtom .int8multirange) "{[1_000,0x400), (1,3]}" == .accepted
#guard classify (.catalogAtom .numrange) "[1.1001e-3,0.0011)" == .refused "22000"
#guard classify (.catalogAtom .numrange) "[-1.00001,-1]" == .accepted
#guard classify (.catalogAtom .numrange) "[NaN,Infinity]" == .refused "22000"
#guard classify (.catalogAtom .nummultirange) "{[-infinity,-1e8),[1.20,1.2]}" == .accepted
#guard classify (.catalogAtom .daterange) "[2024-02-29,2024-03-01)" == .accepted
#guard classify (.catalogAtom .datemultirange) "{[2023-02-29,)}" == .refused "22008"
#guard classify (.catalogAtom .daterange) "[,5874897-12-31]" == .refused "22008"
#guard classify (.catalogAtom .tsrange) "[2024-01-01 23:59:59.999999,2024-01-02)" == .accepted
#guard classify (.catalogAtom .tstzrange)
  "[2000-01-01T00:00:00-05,2000-01-01 04:59:59.999999+00)" == .refused "22000"
-- Unbounded and separated endpoints do not need a particular session offset.
#guard classify (.catalogAtom .tstzrange) "[2024-01-01 00:00:00,)" == .accepted
#guard classify (.catalogAtom .tstzrange) "[2024-01-01,2024-02-01)" == .accepted
#guard classify (.catalogAtom .tstzrange) "[2024-02-01,2024-01-01)" == .refused "22000"
#guard classify (.catalogAtom .tstzrange) "[2024-01-01,2024-01-01 12:00 UTC)" == .outside
#guard classify (.catalogAtom .tstzrange) "[2024-01-01 00:00 IST,2023-12-31 22:00Z]" == .accepted
#guard classify (.catalogAtom .tsrange) "[J2451545.5,2000-01-01 11:59:59]" == .refused "22000"
#guard classify (.catalogAtom .daterange) "[J0,4714-11-24 BC]" == .accepted

-- Underflow, overflow, the minimum subnormal and the midpoint at zero.
#guard classify .real "0x1p-150" == .refused "22003"
#guard classify .real "0x1.000001p-150" == .accepted
#guard classify .real "0x1.ffffffp127" == .refused "22003"
#guard classify .doublePrecision "0x1p-1074" == .accepted
#guard classify .doublePrecision "0x1p-1075" == .refused "22003"
#guard classify .doublePrecision "0e999999999999" == .accepted
#guard classify .doublePrecision "1e10000x" == .refused "22003"
#guard classify .real "1_000" == .refused "22P02"
#guard classify .real "NaN(payload)" == .accepted
#guard classify .real "NaN(18446744073709551616)" == .outside
#guard classify .date "0 jan 24" == .refused "22007"
#guard classify .date "JD 2451545.5" == .accepted
-- Ordinal conversion uses PostgreSQL's unsigned Julian arithmetic.
#guard classify .date "4843.254 BC" == .accepted
#guard classify .date "4843.255 BC" == .refused "22008"
#guard classify .date "4943.255 BC" == .refused "22008"
#guard classify .date "4943.256 BC" == .accepted
#guard classify .date "4801.059 BC" == .accepted
#guard classify .date "4801.060 BC" == .refused "22008"
#guard classify (.catalogAtom .daterange) "[4801.001 BC,4560-06-19 BC]" == .accepted
#guard classify (.catalogAtom .daterange) "[4560-06-19 BC,4801.001 BC]" == .accepted
#guard classify (.catalogAtom .daterange) "[4801.001 BC,4560-06-18 BC]" == .refused "22000"
#guard classify .date "5874898.365 BC" == .refused "22008"
#guard classify .date "42949692960101" == .accepted
#guard classify .date "1999090900000000+02:60" == .refused "22009"
#guard classify .date "1999090900000000+00:10" == .refused "22008"
#guard classify (.timestamp []) "12/31/294276 24:00" == .refused "22008"
#guard classify (.timestampTZ []) "294277/1/1 00:00:00+01" == .accepted

-- Numeric input is shared by direct casts, ranges and multiranges.
#guard classify (.numeric []) "0x_1f" == .accepted
#guard classify (.numeric []) "10.0_0e+0_2" == .accepted
#guard classify (.numeric []) "0o7__7" == .refused "22P02"
#guard classify (.numeric []) "0e-16384" == .refused "22003"
#guard classify (.numeric []) "1e1073741824bad" == .refused "22003"
#guard classify (.numeric []) "1e131072bad" == .refused "22P02"
#guard classify (.catalogAtom .numrange) "[0x_10,1_5.999]" == .refused "22000"
#guard classify (.catalogAtom .nummultirange) "{[-0b100,-0o4],[1_2,1.2e1]}" == .accepted

-- MDY, ordinal and compact dates, signed years, sub-second and zone ordering.
#guard classify (.catalogAtom .daterange) "[2024.060,2024/2/29]" == .accepted
#guard classify (.catalogAtom .daterange) "[20240301,2/29/2024)" == .refused "22000"
#guard classify (.catalogAtom .daterange) "[0001-12-31 BC,0001-01-01)" == .accepted
#guard classify (.catalogAtom .datemultirange) "{[2023-2-29,)}" == .refused "22008"
#guard classify (.catalogAtom .tsrange) "[2024-01-01T123045.1,2024-1-1 12:30:45.099999]" == .refused "22000"
#guard classify (.catalogAtom .tstzrange) "[2024-1-1 00:00:00+00:00:01,2023-12-31 23:59:59Z]" == .accepted
#guard classify (.catalogAtom .tstzrange) "[2024-1-1 12:00:00+4:-12,)" == .refused "22009"
#guard classify (.catalogAtom .tsrange) "[2023-2-29 23:59 :00.9999999,)" == .refused "22007"
#guard classify (.catalogAtom .tsrange) "[2023-2-29 25:00:00+16,)" == .refused "22008"
#guard classify (.catalogAtom .tsrange) "[2023-2-29 12:00:00+16,)" == .refused "22009"
#guard classify (.catalogAtom .tstzrange) "[today,)" == .outside
#guard classify (.catalogAtom .tstzrange) "[2024-01-01 America/New_York,)" == .outside

#guard classify (.catalogAtom .tsquery) "bad &" == .refused "42601"
#guard classify (.catalogAtom .tsquery) "!(a | b) <3> 'c d':*AB" == .accepted
#guard classify (.catalogAtom .tsvector) "'one two':1A,2B" == .accepted
#guard classify (.catalogAtom .tsvector) "a:0" == .refused "42601"

open InitialCatalog.SearchNames
#guard path "PG_CATALOG.\"english\"" matches .ok ("pg_catalog","english")
#guard path "\"not.a.schema\"" matches .ok ("pg_catalog","not.a.schema")
#guard path "public..simple" matches .error "42602"
#guard path "another.pg_catalog.simple" matches .error "0A000"

end SQLean.Tests.RangeLiteral
