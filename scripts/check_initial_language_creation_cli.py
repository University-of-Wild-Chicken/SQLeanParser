#!/usr/bin/env python3
"""Verify initial language, internal and C symbol lookup, without invoking a routine."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_postgresql_grammar_cli import require


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


# Reviewed source and canonical digests. Only these declarations may reach
# the native gate. The last field binds either the complete pg_proc projection
# or the primary error text, distinguishing missing languages from missing types.
REVIEWED = {
    "81097f4da7aafad2487a3946e9b1557f0b6aa141cb4a15ca319c33f8dd087625":
        ("21f15ca24bea0c623ee673f7490956e3210acbc0241f05eaea31cccae9880bdb", "plperl", "42704",
         'language "plperl" does not exist'),
    "2422ca9c2c58c6d15b559af7ab5bcd830f22e6b0218192c5c0320c25f450db2c":
        ("d87d588a66239cfb0b3b1012fbf62a3333aade7a6382272a38840e8450b70ca7", "plperl", "42704",
         'language "plperl" does not exist'),
    "4cce2080f30318606bc797c78565957d2e79b687140426de5cb3ce5d40986e0d":
        ("b1937e7be4ce41798742eba822631f39bda25485315dbc86f429b302e965a9e8", "plperl", "42704",
         'language "plperl" does not exist'),
    "bb3cd331c4efc6671a6813f676dd48c4d8d35ef6e6b0157c7c943b3052dd2697":
        ("13145c067cce4c34a0a677e3e0c8bd159b824f03fd30e1fb611c6b0920aa2eb4", "plperl", "42704",
         'language "plperl" does not exist'),
    "89ea130289fc1f3115602faff8c1da908b355d12000147622115c10e450f7dda":
        ("6b22dcca49c762c502e6f269909aebe9e86112e31818a50f0bf0838f3ba9e47e", "plperl", "42704",
         'language "plperl" does not exist'),
    "bebe8d27d18cb2f52a3a1d2a3bd51f767436ba2b4c3bab725b77c1ae9e93fe9c":
        ("b995e717d040c0affe23c772c0c08566d7896bfbfe1ee25343f94979d1a2101d", "plperl", "42704",
         'language "plperl" does not exist'),
    "9283c749d300cf38a87bccfa79c975f93473e5eb8f142fff100e5cce2ffe2e72":
        ("d2ebda0c3c6fba9819d082eb8d92ca3d92608382ce65a99633a9abb050945658", "plperl", "42704",
         'language "plperl" does not exist'),
    "4f10d761dc7e51748cd35a35f6b862f9fe904a34a2b5e7c9709411745c930ca9":
        ("ee6c5710ccad0940bb6c03b44345a4fe1c311cbedb5eb31c07b97428ba7a3a83", "plperl", "42704",
         'language "plperl" does not exist'),
    "0ca80cbffbe18a8dc76db83afd64e3b829de306a2e8889b1894f685b23626afd":
        ("81e52778cac9a8df298ff458e818e98a7bf4644160010fcb0e9fdca6c48e9d20", "plperl", "42704",
         'language "plperl" does not exist'),
    "bd761112ba98a6cef867c034b9d0ef997efb98335705ef65381f44341c23bc40":
        ("83e34ad7b853b4624cc983b7f5cebecf2c9a3843c554028ace55812a24f87145", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "efec16ad800ba728e56de2a1976b48147bac2bcd0f7ff55f3a364bde643384b1":
        ("32985d993a1b41dca5e09d615e3756f0d910862c426c3d7d036f872a595a30f3", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "d40615c72f2f65d212d107ae56011f986fd713caae11bd0acd8ceaf72321e747":
        ("70e919bfde031265f055f44db25becbb5b950df5f64eea32c14697d828d9f2e2", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "8a9adfbb25d44b7583d93c7ff18bf9f22312e5899631c3f9de8864dc7e12ecb5":
        ("e7a6be460c5bbeea5c30780e561cd59405414fecf91bcaaa76b4f2070ba2a9a2", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "d4587bfeaef18441ab58520f27ab528d801549f8ece3309096c54f3a89a12eb6":
        ("747e2f18529402b39eb0eb29b5d07e86534346e435a0918b607a168f542ac5da", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "1504fd7d24ce1ed564bbed2ef6f269c4f488c2ce136739cc96812e80d3d727c4":
        ("fa6a4a026bab25285352ffdef0714b836ba5b1a9c7509cd9b02c2015307ba892", "plperlu", "42704",
         'language "plperlu" does not exist'),
    "22e24527f357a5f632c85d4dd311d8a050f0906baf4df38645f05f9bab84b673":
        ("dc633987d3f9ac4b7b0f83cb547f8555d8c2c4569db7da8e3ae3c0ccf8009e8e", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "e6dc17906d470e5a769eced047cc222dd0125529920a0d465c2a8a26531cdb09":
        ("e7d6f578312d8459b6fa57ba7acb03cbd2ebd51f7b1e4c023c37152a58fb32c9", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "63e5ae3f0cae53b4cac1c6a491a5ff8912347677ee6ddb845c68816e40e8e75c":
        ("6db513f0069f2833117578217cc8474eed276c1d35dac280f8c42506978a82c0", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "004633bc478cb8fbf59942016ec39513d1ad0f976fff01d7c5e4ba4e7f468748":
        ("c3510eae5e31b2517e83e44d48ebcef65c09be456c3d19570a23441255d47ea3", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "d102e8445c55644a0f20758ba2f9c4a83a1251deb70d31dc72c7a040463c0f31":
        ("2dc1209078ab8e9acb1c6b4e3e7ddda53221dfbae375f2bcca64f3c6420a0137", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "802ac1a7ca6fad91f693690a1ceba3416a8e00a59d6aa370aebcb821fdef8b95":
        ("1da95edfdcbfe97a212713b88f13933e6d8da1109ff189e4bef244e2411cdaad", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "cd12560f0059e21d85844527b7802aa3659adb072c14ce5b818ebce7459be24a":
        ("0bd2424e3c02e996f8fa7462a81aa0b4832db3e5bf325a0c14e9cb10d35ff64f", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "1be41e19a17ff0dd3e402743e4757e6a8b0cef728d7be4df0d0f001b137a239f":
        ("9fd7bc160b00f709e7674cf1e22a64ecfd45c32a403b97208e0a380e666e0fd9", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "0463fc052a8d48f25c35fa25b9e6beb32d4749e7542ae47a661d3f8958bed5c2":
        ("165ddc6a7309999873413573667634b2c113f8523347bda392017521378b1584", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "bdfb6bbc3dc846977992ac1a8c3e900e354473330edea239456df04c3094e918":
        ("949ea7c9d889a544df4d0ad04e3555bd98dd2ec071bb7fc4c2f0a81b0fb33707", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "d9475718d2ef3a3033295ae56aaf5b299b7a3722d6f6b39318c0d06a6be52e27":
        ("d5f669f30c32fef4f0d819506e9ea96193617bc3964f6902f4ccc6f4965c9d3d", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "d11887034c79f4d1be668b937ff84ea94af2df93bae797f4f9ac9fca86d3e868":
        ("6daaed020bdcf80351aad6bd1b6318aaebdaacd4d1d141f33c432c64710d2cde", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "bd3aa581ada87cc54479c896bf747af52bcda06847558e35012ebfdac29848f1":
        ("1c4953aba1a7ebd2346b5a166a1ce5b78b55e70d32d6850fa18565457c77a0e1", "plpython3u", "42704",
         'language "plpython3u" does not exist'),
    "da0172aae6d02c13d0356dfa6739742becde6d253d07c5f53f789087e16a1b1f":
        ("da1e5255631710773cbe9a381a8cee46799da11c06cc1aeeb420509dc49a3629", "plperl", "42704",
         'language "plperl" does not exist'),
    "8768a21909ddd40dbc5cbd727cafc70cd525a9cda0d7a2db4098bfd5570f9762":
        ("3281375ff07349f4348dea344280b15fc5fa217e244ce52a14ba96dea7bdda3a", "plperl", "42704",
         'language "plperl" does not exist'),
    "47adb747fca74fc89523d660dbd1552a937cb8a644b27205056ad8d7f477d4e4":
        ("f280e27d5850da1f9ab597027a11b044091c9d1cbbc7ad3a5585001f8b220f13", "plperl", "42704",
         'language "plperl" does not exist'),
    "119a83349e0a169764bc0610ec6f5f8053e60f2c55d598872c6e679b97cdff4a":
        ("56699cb3cbf2856f202c515284622dd5ca143d545f75809593eff71d26d5ebca", "plperl", "42704",
         'language "plperl" does not exist'),
    "d9b95693fdca5090ed767ba03f5c41ba0e2377500815d3f8d4896fc01af4991c":
        ("c7b4cd303e9b8492353a26d0c34ea227e0f5390aa7f1adfbdaa803c52d52fae6", "plperl", "42704",
         'language "plperl" does not exist'),
    "b6f1312b586f2d396595ffcaebd5b0ab5c2fd2cecbe817d19a14f08105aadcba":
        ("a6cab5915bdb2b5349c0cbc643ea5097892a13f875e3acb93302d9a502bab70c", "plperl", "42704",
         'language "plperl" does not exist'),
    "ff68beea09cf04d2c74a7f3881e23a3f817e3ea7cb1696355da5db4d9e7649ec":
        ("91bc79904131d93ee0e8d1db1a889275fd253fb160f636597d282d0f1d6c3aec", "plperl", "42704",
         'language "plperl" does not exist'),
    "0fd53c08bb4bef8bebbec92cc8ae45a28f0ab7dc83e4cfa82857dac5cdaac13a":
        ("c3bb979f5d44b5cf2857c8a74a514dc2011d0c279578c1f83a0c9ce687d162da", "plsample", "42704",
         'language "plsample" does not exist'),
    "7c447b6b086e479388b30562b101941aa3f13d0613b389ceb828ba1ce1bae4ac":
        ("5525660e1abaefd7bae8c006cf51d9002314ab28343c845300920e5feb9f482a", "plsample", "42704",
         'language "plsample" does not exist'),
    "dc5707d2310510a86a6f90b8ef234214d091e2358fba8bf39c812d53edfdce67":
        ("213302d7af1ad934356d06d6514013e7fa47c3afe14c69a12547ea4eb0ffa405", "plsample", "42704",
         'language "plsample" does not exist'),
    "072e9c9c0b15b0258dc06be1d246629545977d335c5ffc5bafa24d476d0a16c1":
        ("46f7ae85cc11cffbf1c978f0c4b185a151e01a521f8cc797c55f3d87cf5ff7c6", "internal", "42704",
         'type int8alias1 does not exist'),
    "ee59759ede6009cae8da4b3d240de82718094efce8a89c33c1852196e5f77aad":
        ("0dec82e650be5086ccdda76603a3738bc38ae591c73712684abd1c254f0aa5a4", "internal", "42704",
         'type int8alias2 does not exist'),
    "abfd20d0365b62672832a4eb759fa0301c633231fdab73da0bc002b315d8a5d3":
        ("0b2155356c7cf0ce27a89d64d422ac24c9293d35935816f8b5519e523e21c818", "internal", "42704",
         'type int8alias1 does not exist'),
    "02a2c253bf17928adc9fdadef91eb312cd3118c50ce4019f5f29e99a879a5c40":
        ("aad74420b931979abfd479b0519fc908f68f99e5fc523f2ab7e5b8d7d48ab896", "internal", "42704",
         'type casttesttype does not exist'),
    "c785a10d4a2819ad204afa8ba2798f97acc33943839480259a0cd8b1715798f7":
        ("a3f28a8c152d1613e179e9b328e65e880339c45fc431854e3eeecf1e166ddd74", "internal", "00000",
         '84c5cfc0f9ff7643b7784acdc79214759bddcd2d74c2aa562c9d79f21938d62f'),
    "c5b25d74070aa9fa0021722ec1edfc832a33fd5f992190305f73d7b12fad3de8":
        ("a1f35c67161404be4f030588201a63831b304f95f042f16cf39f58a2ba8ad524", "internal", "42704",
         'type int42 does not exist'),
    "f5d3e412e86c5b1f87ca6b034af0180bda20b00847183074f062c0e849e47a8e":
        ("1934df112f23212b82e0c1b94ec556ad052704bb4f59a52393e32233fed22307", "internal", "42704",
         'type text_w_default does not exist'),
    "707b75aec1ce13f12daa167440a2f69d53eebe560786439de4fd5aabc164df4e":
        ("a7bb7699de4418e246b398fe9c226c4513490a743a6fa7f73c948f6a2b235fea", "internal", "42704",
         'type base_type does not exist'),
    "d30a02c6840454260192f211fd5cfd1eb54f187c8c630427989ad6f5d12499c4":
        ("9355ae6087e6aea1c20329468a9b11252d453da1cdaf0814e9dbce48b663aa30", "internal", "42704",
         'type myvarchar does not exist'),
    "f61b5334c3fd20be7aaca2511ce680c0d73243ff19939a4a1aa1b383bbafd6a7":
        ("05bbaee1e3e0be72cb19df8ac82efb6bad01ec1f3cf064568904a1b42571ec51", "internal", "42704",
         'type myvarchar does not exist'),
    "95e96fa78cd47c652391df5f930f523136382c7bddbe00b46ac40ea5d75a220e":
        ("7d1d77b411346bf45551541c15e792ede8d8f209ee03c9adb2d86a53fe03d6d0", "internal", "42704",
         'type myvarchar does not exist'),
    "b59ac236c43707df2c8840910f9145c05986407c0cb866ee4da26062cbcb83fc":
        ("32b017e4845dd2f46ce7f207f4361342bb804f01ab94b322467523a5a782f4b5", "internal", "42704",
         'type myvarchar does not exist'),
    "69bb2d55a9b3b8ec17447245cabb59478a1dc5440a10a955575f431b6c02b073":
        ("1c5a4c9154f9dba8fa738f478de22759ef86f78bd133bedde60ab384d5a3169a", "internal", "42704",
         'type int8alias2 does not exist'),
    "65fd3134edadb0abb336616447a5013b97af1ee965e8b1192e69a6f3fa77159a":
        ("0ec397ff471701d906857c4a9903ef79117e31a1ac246cd00065647258f3d777", "internal", "42704",
         'type int8alias1 does not exist'),
    "5da83638f7d0a82f9a17704660aa0e725e1b86ce2ced4ab67d44252542bedfaa":
        ("00198d72fc818d7e109789520db2c44252bfbbdd6d81a0dd9819770a2a3c49cc", "internal", "42704",
         'type int8alias1 does not exist'),
    "11c01b929b93a50eb72e2a99aebbbfa6ab0a8879af1fc1a29e91a002e1f1720d":
        ("b13b0149abea6a47d087a594a522bdff0345970039378ac3f0c8033e2c305594", "internal", "42704",
         'type int8alias1 does not exist'),
    "ad61c0d5c2278c0a6e3136efadac6367485c54a52be541efd36bcc92dcff779b":
        ("addba9315e429a810d37468f13b2c439ab90a7b8b6475a869d837032e306ab51", "internal", "42704",
         'type int8alias1 does not exist'),
    "331c391a5c9d26688843dc05437afb25874386b172f19ece1314c5dbcbc97ab2":
        ("ceda224913804d7c2d5c575ee782b1992aa33232b28e7cbada284c491267c6ad", "internal", "42704",
         'type myint does not exist'),
    "aa04b4b27345d0ffc61847cef319cedb29b0e1d7dcf96313f97947f1e9da2658":
        ("bb33184be035fdb7ed1a76f6821d27d447ad803168ac45b29c2a816e251fca9a", "internal", "42704",
         'type myint does not exist'),
    "bed0085680bd6b6eac56b368c74e363f5a80e779bf20e9723b88348e5f7fc9aa":
        ("ff658c0a4ce98c76e63555df9b37229896836219d227e88923dd8b20f0a37535", "internal", "42704",
         'type xfloat4 does not exist'),
    "40cc47bd28d925932a421d3d266f5b977f3ba5f53a2eab82697bd06e401671b0":
        ("8a5b7128478ae74ed18b176bc9cbf3c95210e3230bfcb65c7f3377ca05e1cb05", "internal", "42704",
         'type xfloat8 does not exist'),
    "afb0b24f00bad1a29cc8342f6334ea42f029d5efcc5e122ee4d4b4956a583498":
        ("d62f4286d41ad930d4de4f1ad8b9a76fdb8dc601b5a1e1abad1e2edef9209ab6", "internal", "00000",
         '6f37b2fb96133fdd5bd154164d13292218bfe06c791606555a38ea21e66e0765'),
    "c19d4766f42f6b673b53a239ebafa382a2db7b52f3c12137ff634e7ce500c3b0":
        ("5ced790494b1e5b50020d2632576d8ba7175e06dff2fb769581be58443d34e77", "internal", "42883",
         'function test_support_func(internal) does not exist'),
    "c2a3394b103b5bf2f3e7c4a3eabc99ffa7dcb90a01b024e7840af9796819a9ec":
        ("3c80a1854bb37976d9c7d2459715b1d3f4868eed6e95010c501563b748cca859", "internal", "00000",
         '26025c42ad97b83610e56955d6dd8dc2f05cbf33e8f4eb6a5d4f231214361035'),
    "ea2476c92aa24c901b15a86401ffb3b648264b7219ef2e4394a7305c161ff22b":
        ("67f3b4da0987698bec804e8442eb0db6931a0012874a686a4ba16b58fb504556", "internal", "00000",
         'f494275aea1e914b7fa22892401ce3102b4e498b7b749bb27592e86a8a1bffbb'),
    "6ffb9b4445dc853d491c112aa0040b68d81efd0b14bf615d680774cf7039551f":
        ("8ff06aa641977a3162fab64bee5550b8d94747864a79357c6470ed400a2e493e", "internal", "42704",
         'type sqljson_mystr does not exist'),
    "d55a05ca99432370f3ac25019e418c798a927e6b9bd5c81d07fc29c4b9da672d":
        ("9701145f39e1fa32843973af7380c811bcefa96b9a87e9c7fd9ca45ce30c6ba6", "internal", "00000",
         'e7e8c76c91804e0668aec165c737dc44b4c26bd135b2da4df7c12de639710d7c'),
    "f220b0affe262f8dbdcefe44f04922ac04954c9af2e1ac1e6fecbcf030a8a544":
        ("f00d6d2f3df327a5d87901c579fd352adb0e5af16851fa99fc412e58842520be", "internal", "00000",
         '0ebf92cd4468c60ae125b3d59e8f12dc7551aabe31b587f1626f199731036473'),
    "9d6aade6d780aebcf2028a28ac8695bd745a0f8f81c87a99384987ca072fce49":
        ("41d1f7cc60449f6ca71faa645a491876084796c232f0af2b77689d1acbb28dfc", "internal", "00000",
         'b8c1ca146ed9a12f16ae75ebd0e49d57b2088a5e2b48c167177b93c7ead1e490'),
    "79f8b9028806491263846df009500efa5c92af04f8507da9885c97407551709c":
        ("8bb4da668ca864ac459ff936350ec8afdeb766b4593af44884c26104dc61f833", "internal", "00000",
         '2942d1f35f6c77818ee27134fd69dc9ce2a12a74d3af73edc91e74999405677d'),
    "3417c38944a1d5103963610dd46794222ea9171a4adba848cf1845c3d2dff685":
        ("5623180730df8eb095ab60d84f714a55750b3fdceaed75905b739da3f6870069", "internal", "00000",
         '2f6636e82e0370a61fc5eb487d52816cf3c71dd28ff2602bc3033c7811315efb'),
    "a09c237776156aae2274237174d65094130b909fc7697fedc396ae98ce6118ac":
        ("fd6acfd764bfd71ebb6aee4f5f1ce58f9064997822b218648407400d11d30a3d", "internal", "00000",
         'eb4bdf6c40e25b67d9a4002aaee1df4a2866d9f2f76ba9246651c3126e3c53ad'),
    "40760a466410c3e0560fe1af4d73c88dc982a1f19131d041b38b7511fc64c167":
        ("da3222e8e692ba2ca77bbc87a2609653947c08571435678ba0359a640c26d9ad", "internal", "00000",
         '882f9e740822dd14adb476109b967369cbfc025e9b76b75417c7c6d0d42e096e'),
    "bd927e7abee8431ea72ee25b317d577c4e2449cc1e595474447087e76cd55711":
        ("5f263696a6c478db4b20564d591bad8107b8e9fddfea08e45379df79830b2fae", "internal", "00000",
         'd588a13a5d79b604949708b1214dd7cbe3f8ded8aaa084d45c807afd0d6658d3'),
    "c2140ebc5e5954f3889d671a78255aa7dd8242e1c7328bb9af8847b2a88dd460":
        ("e25af2987423dd8e3e7bfc1de7e4336771e61fbf0aa803ce6851ad70bf5aadc7", "internal", "00000",
         '5a434288483e7cdf5e57cffe35df3689695a78e3479dac1d0bc557ef9ab61d20'),
    "08daad9b5021c7d3784d748522be74da0e423b6eff731b0ea1c6f6e2dba6e22f":
        ("8ab170c1726f6be4c8ca1ef0ff9e11571764701d22d89c89c7272c71764e710d", "internal", "42601",
         'type modifier cannot be specified for shell type "myvarchar"'),
    "7ce4113515e266472accd20ab6d6f82c8c81a1f81a6d3dd718d769de8ea40f5b":
        ("49723025c4314d6b5221344832251dd37a47ba7f7e780be27148b6624d2a1455", "internal", "00000",
         'bb152d55683f0e9a0c0b560cb353135d5f613a947ec15d3fbce9699ec3981255'),
    "4e9df1a2e579edb148949e7d01c71a7842e49ba7d6dd5730fae8dd8504226ff0":
        ("90816212877755cf151d1af1c8bad9faedb0a79a845405f4fc30c2e80ca4388e", "internal", "00000",
         '9eb6bd3a24313f9e83367d7aca12bc07a41ebebab45755f9255fca65bacffffe'),
    "136e195a772944dafb53f7e3ce19bd9e7f026f81a772248de3b9bd82b58733f3":
        ("a2febbf743dd0207c0f9cdc4430479397b2035caa9346b3c5288b69992a9fd1f", "internal", "00000",
         '65c576dccff0327f7ae9d58ec7b0c87bb5b2b2f102133af3c440d839d75ad716'),
    "20e23f6d55eb7cef7463778ea1805e7a18d94eefd6e96cdef11c6afa8e88477a":
        ("3ffeecfde1d3b7bfbdfb4b379a5d5afe4f9b4fe4596368c6cfd64be790132d4a", "internal", "00000",
         'cda11d2e0ae24273bccfcb6e6dcfb4b5d7a118318f8d05472d01538a8d6081d2'),
    "a91ea35075f4829d807687854190d8bd27b4d7c75410933becc6e39d8faa7632":
        ("16d9cc213b19eb620a152dea20bb2c111494a4c27cbb0499259956a299de39d7", "c", "58P01",
         'could not access file "$libdir/hstore_plperl": No such file or directory'),
    "d9322dd7dbf74a459f62cc2bd7503195673e0c9477134cca5324bce3f2bf7bf3":
        ("371e7c6dfbbfeeb7c2d89a8b17202e540dc3489c10039a8da77d471cc0bc4c57", "c", "58P01",
         'could not access file "$libdir/hstore_plperl": No such file or directory'),
    "5766ede971091d421a426a3076a0fbf6b40984b010b3eb6ca1f0c8659fe02eb4":
        ("b90afd80150abece7d19b7dbe0907caf13a2df62eaeb5b96e317004459a36342", "c", "00000",
         '1877047f20cf12a8fa5a5e9a8242f15ec6df36496bf747a20731b12d6f0326fb'),
    "4dfc9bbd158aace7e271d50bf464104bb2d69b34843e8b1325c5585c3f761817":
        ("64cd18a362b7aef52a0789c773c0aaea6531ddc2ef9585fd599587e240b3f991", "c", "00000",
         'b2a178d61a8c3f40b8bea38d41fcd31da509a3972d9dd3c06f018dfdced8785a'),
    "8b71952399495ad40e6b63035df2e213372b87f2a40728e59fc4ba3d0305e1ff":
        ("129d63d9f1640da715e69260f0d776b7483d69b3b731d7cff87e9e6ad5f07dbd", "c", "00000",
         '6767d19bd843dc4894948616b9b89a14b08fa8cdd63955e6c635414e3945f0c5'),
}

TABLEFUNC_SHA256 = "c71cdc308c8e9fb04c5049490f7f2f30033eb393328dbc3283444f6cd7cedd8a"


def check_libraries(pg):
    # The native validator may load the object file. Only the verified
    # PostgreSQL 16.15 package in the private cluster may enter this path.
    psql = Path(pg[0]).resolve()
    require(psql.name == "psql" and psql.parent.name == "bin" and "-h" in pg and
            Path(pg[pg.index("-h") + 1]).is_dir(), "expected a private local PG16 cluster")
    lib = psql.parent.parent / "lib"
    require(not any((lib / n).exists() for n in ("tablefunc", "hstore_plperl", "hstore_plperl.so")),
            "unexpected loader search result")
    require(hashlib.sha256((lib / "tablefunc.so").read_bytes()).hexdigest() == TABLEFUNC_SHA256,
            "tablefunc binary differs from the pinned PG16.15 package")


def receipt(key, canonical_hash, expected):
    record = REVIEWED.get(key)
    if record is None:
        return None
    spelling, language, code, observation = record
    require(spelling == canonical_hash and code == expected, ("changed language declaration", key))
    return {"language": language, "creationSqlstate": code,
            ("procSha256" if code == "00000" else "message"): observation}


def probe(pg, text, key, canonical_hash, expected, contract):
    from check_create_schema_cli import native
    from check_language_routines_cli import PROC_ROW
    result = receipt(key, canonical_hash, expected)
    require(result and digest(text) in (key, canonical_hash), "unreviewed language declaration")
    require(contract.get("stage") == "language-creation" and
            contract.get("profile") == "sqlean-pg16-language-routines-v0.1", (key, contract))
    if result["language"] == "c":
        check_libraries(pg)
    if expected == "00000":
        # Observe the exact row and its result type in the same transaction.
        # A shell is identified by the actual pg_proc -> pg_type reference.
        query = """WITH registered(details) AS (""" + PROC_ROW + """ WHERE n.nspname='public')
            SELECT json_build_object('row', details, 'type', t.typname, 'schema', ns.nspname,
                 'defined', t.typisdefined, 'kind', t.typtype, 'array', t.typarray::bigint,
                 'input', t.typinput::text, 'output', t.typoutput::text,
                 'defaults', pg_get_expr(p.proargdefaults,0))
            FROM registered JOIN pg_type t ON t.oid=(details->>'result')::oid
            JOIN pg_namespace ns ON ns.oid=t.typnamespace
            JOIN pg_proc p ON p.pronamespace='public'::regnamespace AND p.proname=details->>'name'"""
        actual = json.loads(native(pg, "BEGIN;\n" + text + "\n;" + query + ";ROLLBACK"))
        proc = actual["row"]
        if not actual["defined"]:
            require(actual["schema"] == "public" and actual["kind"] == "p" and actual["array"] == 0
                    and actual["input"] == "shell_in" and actual["output"] == "shell_out",
                    ("wrong allocated result type", key, actual))
            proc["result"] = {"schema": "public", "name": actual["type"], "defined": False,
                              "allocation": "fresh-shell"}
        require(actual["defaults"] == ("1" if proc["kind"] == "w" else None), ("unexpected default", actual))
        require(proc == contract.get("outputRoutine") and digest(json.dumps(proc, sort_keys=True))
                == result["procSha256"], (key, proc, contract))
    else:
        run = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose",
                              "-c", "BEGIN;\n" + text + "\n;ROLLBACK;"],
                             text=True, capture_output=True, timeout=30)
        error = re.search(r"^ERROR: +([A-Z0-9]{5}): +(.+)$", run.stderr, re.M)
        require(run.returncode and error and error.groups() == (expected, result["message"])
                and contract["diagnostic"]["code"] == "postgresql." + expected,
                (key, run.stderr, expected, contract))
    return result


def sources():
    from check_vendored_postgresql_cli import source_spans, vendored_sources
    found = {}
    for _, path, _ in vendored_sources():
        sql = path.read_text()
        for kind, start, end in source_spans(sql):
            if kind == "sql" and (key := digest(sql[start:end])) in REVIEWED:
                found[key] = sql[start:end]
    require(found.keys() == REVIEWED.keys() and len(found) == 83, "missing reviewed declaration")
    return found


def main():
    import argparse
    from tempfile import TemporaryDirectory
    from check_postgresql_cli import connection
    from check_initial_creation_cli import direct, native, typed
    from check_language_routines_cli import SNAPSHOT_SQL
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as temp:
        assert native(pg, "SHOW server_version_num") == "160015"
        catalog = json.loads(native(pg, SNAPSHOT_SQL.format(existing="false")))
        languages = {l["name"]: l for l in catalog["languages"]}
        assert set(languages) == {"internal", "c", "plpgsql", "sql"}
        assert languages["internal"] == {"name": "internal", "oid": 12, "trusted": False, "usage": True,
                                         "validator": 2246, "inlineHandler": 0}
        assert languages["c"] == {"name": "c", "oid": 13, "trusted": False, "usage": True,
                                  "validator": 2247, "inlineHandler": 0}
        check_libraries(pg)
        symbols = native(pg, """SELECT string_agg(DISTINCT prosrc, ',' ORDER BY prosrc)
            FROM pg_proc WHERE prolang=12 AND prosrc IN ('contsel','dsin','int4eq','int4lt','window_nth_value',
                                                        'int8in','textin','int4in','boolin','varcharin','varcharrecv')""")
        assert symbols == "boolin,contsel,dsin,int4eq,int4in,int4lt,int8in,textin,varcharin,varcharrecv,window_nth_value"
        assert native(pg, "SELECT count(*) FROM pg_type WHERE typnamespace='public'::regnamespace") == "0"
        empty = Path(temp) / "empty.json"
        empty.write_text('{"tables":[]}')
        counts = Counter()
        for key, sql in sources().items():
            item = typed(sql)
            canonical = item["canonical"]
            expected = REVIEWED[key][2]
            for text, current in [(sql, item), (canonical, typed(canonical))]:
                contract = current["static"]
                assert contract["status"] == ("valid" if expected == "00000" else "invalid"), (text, contract)
                assert direct(text) == contract
                checked = direct(text, level="checked")
                assert checked["status"] == ("checked" if expected == "00000" else "rejected")
                assert checked.get("outputRoutine") == contract.get("outputRoutine")
                assert checked.get("diagnostic") == contract.get("diagnostic")
                from check_external_actions_cli import inspect
                inspect(direct(text, ["--schema", str(empty)]), contract)
                probe(pg, text, key, digest(canonical), expected, contract)
                counts[expected] += 1
        assert counts == {"00000": 40, "42704": 118, "42883": 2, "42601": 2, "58P01": 4}, counts
        # The initial registration gate checks these release- and
        # package-specific outcomes, including passive C loader premises.
        for sql, code in [
            ("CREATE FUNCTION f(text) RETURNS new_shell[] LANGUAGE internal AS 'int4eq'", None),
            ("CREATE FUNCTION f(int) RETURNS int LANGUAGE internal AS 'unobserved_symbol'", "42883"),
            ("CREATE FUNCTION f(int) RETURNS int LANGUAGE c AS 'unobserved_library'", "58P01"),
            ("CREATE FUNCTION f(text) RETURNS SETOF record LANGUAGE c AS '$libdir/tablefunc','unknown_entry'", "42883"),
            ("CREATE FUNCTION f(text) RETURNS internal LANGUAGE c AS '$libdir/hstore_plperl'", "42P13"),
        ]:
            actual = direct(sql)
            if code is None:
                assert actual["status"] == "valid"
                assert actual["outputRoutine"]["result"] == dict(
                    schema="public", name="new_shell", defined=False, allocation="fresh-shell")
            else:
                assert actual["status"] == "invalid"
                assert actual["diagnostic"]["code"] == "postgresql." + code
            projected = direct(sql, ["--schema", str(empty)])
            if code == "42883" and "LANGUAGE internal" in sql:
                inspect(projected, actual)
                continue
            # The empty schema permits an independent initial registration
            # after the supplied catalog lacks the language inventory.
            assert "languageAction" not in projected and projected["externalConditions"]
            assert projected["priorDiagnostic"]["code"] == "language_routine.catalog"
            assert projected["stage"] == actual["stage"] == "language-creation"
            assert projected["profile"] == actual["profile"] and projected["status"] == actual["status"]
            if code is None:
                assert projected["standaloneRoutine"] == dict(
                    routine="f", rule="array-shell", shell=actual["outputRoutine"]["result"])
                assert projected["outputRoutine"] == actual["outputRoutine"]
                assert projected["arrayShellResolution"] == actual["arrayShellResolution"]
            else:
                assert projected["standaloneRoutine"] == dict(routine="f", rule="registration", languages=["c"])
                assert projected["diagnostic"] == actual["diagnostic"] and "outputRoutine" not in projected
        record = "CREATE FUNCTION f(text) RETURNS SETOF record LANGUAGE c AS '$libdir/tablefunc','crosstab'"
        assert direct(record)["outputRoutine"]["result"] == 2249
        projected = direct(record, ["--schema", str(empty)])
        assert projected["status"] == "valid" and projected["outputRoutine"] == direct(record)["outputRoutine"]
        assert projected["initialExtensionRoutine"]["symbol"] == "crosstab" and projected["externalConditions"]
        session = empty.with_name("session.json")
        session.write_text('{"tables":[],"rawModeVariables":["x"]}')
        assert direct(record, ["--schema", str(session)])["status"] == "unsupported"
    print("83 declarations in both spellings compared at CREATE only", dict(counts))


if __name__ == "__main__":
    main()
