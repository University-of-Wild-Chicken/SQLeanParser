import SQLean.SessionGucContract.Stock

namespace SQLean.Tests.FixedSettings
open Advanced SessionGucContract.Stock

private def refusal (cmd : GucCommand) := (Fixed.inspect? cmd).map (·.code)

#guard Fixed.names.length == 176
#guard Fixed.names.eraseDups.length == Fixed.names.length
#guard (Fixed.lists ++ Fixed.restricted).all Fixed.names.contains
#guard refusal (.reset "BLOCK_SIZE") == some "55P02"
#guard refusal (.assign .localScope ["jit_provider"] .defaultValue) == some "55P02"
#guard refusal (.assign .implicit ["jit_provider"] .fromCurrent) == none
#guard refusal (.assign .implicit ["autovacuum"] .fromCurrent) == some "55P02"
#guard refusal (.assign .implicit ["server_version"] (.values [.text "x",.text "y"])) == some "22023"
#guard refusal (.assign .implicit ["listen_addresses"] (.values [.text "x",.text "y"])) == some "55P02"
#guard refusal (.reset "work_mem") == none
#guard refusal (.reset "custom.block_size") == none
#guard refusal (.show "block_size") == none

end SQLean.Tests.FixedSettings
