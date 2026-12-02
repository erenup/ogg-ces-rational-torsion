# Verification contents

The core proofs are public scrubbed copies. Mathematical content is unchanged; neutral file names replace source-local names, and non-mathematical path, revision, and process wording is removed. The tables below bind each public copy to its accepted source by SHA-256.

## Proof source map

| Public file | Public sha256 | Source file | Source sha256 | Substitutions |
| --- | --- | --- | --- | --- |
| `MAIN_PROOF.md` | `239e450cbb8db666bb9f13ee4d620505459c3f8c34d808d5c1e6bce8fae6a44b` | `accepted/MAIN_PROOF.md` | `744b92cbe013634309954e206974091b325fc0822d78659a17ff1c8bc08e8b35` | neutral name; remove revision and process wording |
| `SELF_CONTAINED_PROOF.md` | `980494acc0d7bffd6cfbf8baf2cbc84fcadbf451a4ce96338b8b57027a5f28b6` | `accepted/SELF_CONTAINED_PROOF.md` | `e3d8c6cff2134093f651c947c0ecd5fa5479fababd8ddc3b0a47499bd24893d4` | neutral name; remove revision and process wording |
| `THREE_PRIMARY_PROOF.md` | `5a12d4c326b8c184d7693f548f69dcb47d7d379508cf4185778a5728922e5164` | `accepted/THREE_PRIMARY_PROOF.md` | `1432a68f76b519070b7d5f92db62ea8255fe30f46f50332dacb432cd41bef2d2` | neutral name; public checker references |
| `THREE_BRANCH_C.md` | `508d985205482d6cf4564bc12a39a8cb2cea0f33753f6042e5ee9b3e956fa438` | `accepted/THREE_BRANCH_C.md` | `db84e0e86eecf5db1ff4f9ab77deece42344dbf294ada17552423cb2aeaf9a1f` | neutral name; public checker references; remove revision notes in §12 |
| `THREE_BRANCH_D.md` | `1c5c40dde71cd6607c7f4c80b268828438cfd2c263f6c92d23c284a4567d051d` | `accepted/THREE_BRANCH_D.md` | `2a2458cb0e26b81e6c2825714f37d0e319ea231d4db5c084ada72ae08ccc88ed` | neutral name; remove process wording and revision notes in §8 |
| `TWO_PRIMARY_PROOF.md` | `35ba91e9921f3309e147830414e36950d35b84cd12fe64630f9f93dc26469f74` | `accepted/TWO_PRIMARY_PROOF.md` | `9ee31461c2a9a94674110078664d18c9ffa437ed997009fd05bdbfe7b8944d57` | neutral name; public checker references; remove revision notes in §9 |
| `ODD_LEVEL_PROOF.md` | `d2437f3ff51327c68f4c1bb24647219193441154bd0f1d42a292afa2b71a48c2` | `accepted/ODD_LEVEL_PROOF.md` | `05359c7ea5b1dc0a3c6b161cd909342411f2c24fed01fd53ad24c46897464341` | neutral name; external-screening references |
| `TWICE_ODD_PROOF.md` | `f031a5c60fc94f9c10153ace67878b7ac81c059ef25e66a27d0c3d6a0376f0a9` | `accepted/TWICE_ODD_PROOF.md` | `cb4e6a9eb0837da0586189665ccb2cce88e0d9746f463331b32f1a2effe307e6` | neutral name; public checker references; remove the omitted notes pointer |
| `FOUR_DIVISIBLE_PROOF.md` | `48f8a616c35383aab5060a0e0ee21218587071e8711fcd73e07f185b91f8aeb8` | `accepted/FOUR_DIVISIBLE_PROOF.md` | `f640022c97bcf9e262669ed1e466454cd55e17397de77f24f26b63ce4fdf5ad3` | neutral name; external-screening references |
| `J1_MAIN_PROOF.md` | `51fabd9707b40f6c87cde8dabe4b046f0eea346b3601d903b79e45db399e4c2a` | `accepted/J1_MAIN_PROOF.md` | `18bd16153794334a7e0c17855d3fba920d7fe03bc0ab909301fa961fca18f53b` | neutral name; remove revision wording |
| `J1_PRIME_POWER_PROOF.md` | `845800b63f268fc14148d5f9124a00091d06a78c6d8f2de371f5f425627b6a21` | `accepted/J1_PRIME_POWER_PROOF.md` | `34cf09fb89767f32823d5fd46a18c77230e26ff11a671c44e40d1d2c35dee5e2` | neutral name; public checker references |
| `J1_NO_MAZUR_PROOF.md` | `eace88971fa14c936d186e72580827c30062f290c0bc6c1535fbfed930ac148e` | `accepted/J1_NO_MAZUR_PROOF.md` | `0a6ec433ee962e1f5c0e2304cde590c22eb346d137b2e38287ea28ad2fe7a432` | neutral name; public checker references |
| `J1_L3_PROOF.md` | `d09df7986cd0d49ca978d293d81532386909ab8a7022ec02c25508c7fd404a23` | `accepted/J1_L3_PROOF.md` | `d3ddb78f00846aafdaf949c8891bf8be0314c33252632c59d03c15cf33b0f192` | neutral name; public checker references |

## Checker source map

The public checker sources are scrubbed copies of the accepted exact checkers. Logic is unchanged; only neutral labels, public dependency names, and non-executable prose are substituted. The runner pins every executed checker source, all 30 files under `paper_j0/fixtures/v1` and `v2`, the 11 helper and excerpt files listed below, and every recorded output hash. `run.py` does not read the manifests. `deltaB_mutation.py` uses a temporary directory for its mutants, and `deltaB_tables.py` reads the two public excerpt files.

| Public file | Source file | Source sha256 | Public sha256 | Output sha256 |
| --- | --- | --- | --- | --- |
| `j0_three_c/check_p3C.py` | `accepted/three-primary/check_p3C.py` | `b787914ca914df125df2febd79c6e85642ae848b4997888c096f21c6037e1c8e` | `caf31a6e101522c3eb3c2d3b92a2b6742f31eea8ec69456e515b999b2da8874f` | `8ccc409baeb6344a7a741b90bccae065b86a285f03e1498fd604c3e597334c8c` |
| `j0_three_c/check_p3C_eis.py` | `accepted/three-primary/check_p3C_eis.py` | `eea5a219d347d6e82da5c6bcdcf8741d700ed0d09bded1e146d2c59596131229` | `b4aa30fa081ec9f4f4d4b53aa8808dba79a5ed01fac00453d2fcc39cae045f9a` | `e88287716aa73dd4610c9d2321a0ab8cdce75c33fb542cb97643a1e7fbd5fa4b` |
| `j0_three_d/check_p3D.py` | `accepted/three-primary/check_p3D.py` | `a420b8d7757d23352bcec99c47ae5377a8b8ae5fcb54c5192374a0a2232dcdb8` | `bf5ef87dd266e4ffd9fb771828fb8126ebca835d64262430d9e7c40bd4ce227b` | `506547a90bd3fab13e991af96740d136cd367fe2245474fe60285c0ec74e1d0b` |
| `j0_two_prime_power/check_p2G.py` | `accepted/two-primary/check_p2G.py` | `68385184bc4bc09881dcb7a94fe00132ae9614c1584f67dcc44b28b0e526ff17` | `164488baaa321545343b401040841e8c6973ea823cd1d8925c91c4b7146d7bb3` | `2330b003adca2a14e4c289f71e4bb4874cb0747772e30f1c08c010f03030d13f` |
| `j0_two_odd/check_odd_level.py` | `accepted/two-primary/check_odd_level.py` | `97f3e6d9e77d11845e33e8198fcdc56725206a1d06441c508cf6db890ba89531` | `5661a0f827dd0bdbb1874a7078081459a09f62d95778be66c4630482824d02ba` | `84fda89c82f82f72cc22718b08958c024fdd91d5fbac66fcd952906515ee4fb9` |
| `j0_two_twice_odd/check_twice_odd.py` | `accepted/two-primary/check_twice_odd.py` | `ff53f602d8869c2433349f50212282f314a4a9850a39d2626a1f6581bc772716` | `eeb898a4ca6bf8fb3feb54bda324757c4d0727de1f6d958f56e8a28e21f40155` | `c99ce8f6b092752de688f91f8e912f22f4c6b0b818cda248a540811db3e89921` |
| `j0_two_four/check_divisible_by_four.py` | `accepted/two-primary/check_divisible_by_four.py` | `dcdeffe4592a10110009017f800b5573e849d28f091d65f3da370aaef45ff0c7` | `80aa24c1e801c4fc86094dae2cc2ef6e8db6d5f8d68239ffd008eafa1d6bada6` | `b929e52dead337e7d8493257fa4bdba664a13dc402c508ee78496e6002a698e8` |
| `j1_prime/check_cuspidal.py` | `accepted/prime-level/check_cuspidal.py` | `9b4e4ecbc5d5a57f239079c205332fca0f9c6b4ce2dff8f4a2b2d4f75b3cc078` | `790fe897f789a153a5994f2a57a82156c32d06a5bb09802bfab44b92f7d97d93` | `34103ab012fa4f6260d2d0692424ade690ef0cf4449bda33afe4000c93cdf8ec` |
| `j1_prime/check_groups.py` | `accepted/prime-level/check_groups.py` | `e26f90a8cb93164cfc5f6e421e673cbbced3ee31e03ffa35dc0da697b80d494d` | `b5b48aff434c5a7bafe8c23a23c9c6a4206f78bd72db17ce4f739a09b1f122c8` | `d0845df4979ee1070d5162c1905643f3cef45e9b0b1134de547de9a286a6b146` |
| `j1_prime/check_hecke.py` | `accepted/prime-level/check_hecke.py` | `0676ba1cbc1ddccf10bcc047f0ceceb57fde8cd326f7f44b97db52b871f5ac89` | `a361113335649490a3868d289ea2c9e7ba9c6033028b6868f90c3e85a8978e10` | `b0ed513388dc9b7c7631c9b409fb008bfd846803de7623b80210eb3c6493c14d` |
| `j1_prime_power/check_l3.py` | `accepted/prime-power/check_l3.py` | `384d9b29ab77b79fecda926154332cde1998cfaeb4a878a89a9bd3c63094f7cc` | `e44cf9fc2f14158003771c43d98ff255dd0f1aa4dd938acc605946242acb93a7` | `dfde087b2abdbe49db8871bf06784f60cfc2d7b7bf5594437313aac4e9d7fe8e` |
| `j1_prime_power/check_nomazur.py` | `accepted/prime-power/check_nomazur.py` | `e068656e2e28be8359707e0e6fce86eb80ef6efb32dc79dbaa37f33045101b8a` | `d1492fd934bfe3e001fb05de6e70cb67e71bbf341107ae7f0a09d289adc7c6e3` | `96d10e0a5b34847033f2442272c4edb5ccc203f88c8578e32d3668e99853306f` |
| `j1_prime_power/check_ppower.py` | `accepted/prime-power/check_ppower.py` | `bdaeb393380f0a190e009e8226080fef21fb212cddf05202b112a4ff4b42a66b` | `4028908dd5e961a749dce19c3fecf8558bbe5cacc15cd8cc37d88b4abc6f6f5a` | `6ac343e97c911adde8c437c93ac77652366c5f0cfb81d57169f3afd8b9e2ba3a` |
| `j1_prime_power/check_ppower_index.py` | `accepted/prime-power/check_ppower_index.py` | `cd4d70c6bbf80bec1822acb1aa804256ed995888265d37e9f6e7b3656cd652cb` | `cd4d70c6bbf80bec1822acb1aa804256ed995888265d37e9f6e7b3656cd652cb` | `64433ec688d42fcdffc9bfb18063360e82785bcc7afe39b721ca4dbb596abc10` |
| `j1_prime_power/check_ppower_appendix.py` | `accepted/prime-power/check_ppower_appendix.py` | `5e2c180b5d240ea0a57cd7d9395ffea77fbb398235930581e975f32e02eea91c` | `5e2c180b5d240ea0a57cd7d9395ffea77fbb398235930581e975f32e02eea91c` | `09ebddea594aa97f3eb932daec7cee49b5cb43131597fa5c3b5b10bb41024684` |
| `paper_j1/check_orbits.py` | `accepted/paper-level/check_orbits.py` | `238e1818a41bcc692ccc14024de9aa8e8e07c58f2c2062678508aab76d337ea0` | `238e1818a41bcc692ccc14024de9aa8e8e07c58f2c2062678508aab76d337ea0` | `1d890dc7758fed9821e6231001aaed09f63c528e0fccfc6a82848be71f02d122` |
| `paper_j1/check_units.py` | `accepted/paper-level/check_units.py` | `ee0f2388dee10428243ea843e9658c7c389c8a6f29ad304cd352a2bfc993b771` | `ee0f2388dee10428243ea843e9658c7c389c8a6f29ad304cd352a2bfc993b771` | `577ae99651f546f89cba9c39a2f2de9c49091cd66dfc1226baaaa97fc22ec76a` |
| `paper_j1/check_x1_49.py` | `accepted/paper-level/check_x1_49.py` | `1d99511ee57bd6e130ce74b413f307a279c55361cb54d7e112df0a5c840bcef4` | `1d99511ee57bd6e130ce74b413f307a279c55361cb54d7e112df0a5c840bcef4` | `2b806f22ca73cdb808bc6ab8482fbfa0e9536aeb8d124aee7c7672c4220e2090` |
| `paper_j1/mutation_test.py` | `accepted/paper-level/mutation_test.py` | `ecfbe009ca3ca9892d454628a095d94628bb3759c419904069d0089630e9a9f9` | `ecfbe009ca3ca9892d454628a095d94628bb3759c419904069d0089630e9a9f9` | `d4c42a76bfe80b981f5aa5ab6b7ee6cf30591e23f480fafea47d8371c8530775` |
| `paper_j0/check_deltaA.py` | `accepted/paper-level/check_deltaA.py` | `90b0a36c45e6ac7cba72a70aaf9184121286c248497d84e79c7433aad77dae4e` | `90b0a36c45e6ac7cba72a70aaf9184121286c248497d84e79c7433aad77dae4e` | `f6b61bceab2303771d64ef832937d0b026cf72b28e8aeead1aa0aea36ec4124f` |
| `paper_j0/stmt_diff.py` | `accepted/paper-level/stmt_diff.py` | `7447ef3beb28d2b817c551c1544dec249243ee09c6f3346a834ff11ba95ea881` | `7447ef3beb28d2b817c551c1544dec249243ee09c6f3346a834ff11ba95ea881` | `17bf1572210fc2244a96840019b8db7ed701d73b32b79f1f176332654e1adf25` |
| `paper_j1/deltaB_check.py` | `accepted/paper-level/deltaB_check.py` | `831b6cc9edbf092a16f47c5240530623bcdc2f149c2331257cb3bc279c09ca44` | `831b6cc9edbf092a16f47c5240530623bcdc2f149c2331257cb3bc279c09ca44` | `bbc158c94c27639c758e42afab4abcbd8a1301bdc4b9750f62fb2a9167c4dbce` |
| `paper_j1/deltaB_mutation.py` | `accepted/paper-level/deltaB_mutation.py` | `fcd0720af56f31fa63d58c681b2a257a0629f9182478e6559d5540c850c20687` | `65276fe3f38962080c8287c2d6b39fbca499710775d82ece77115762c25d3985` | `4c123500443ba681fcfb9b74f1aa9da1b5ce7586675ca0ef8e94bfe96cec50ae` |
| `paper_j1/deltaB_tables.py` | `accepted/paper-level/deltaB_tables.py` | `47fb06106870e5c2b09be24a3c936ca8a646abf3dba25f501933eb62bf30ac93` | `09c0668505e987fe639f6597e41879edb9e92d75a9bcebeffc559c5dfc8fcbdc` | `6e4bbf78e2880a238d8b704452eabb819cdccd29d6c9d859d93cea7707482586` |
| `paper_j1/v22_check.py` | `accepted/paper-level/v22_check.py` | `7ea6dd59ea66fc3b4708c6b7ff8077f7a93c3ffcf060f3e1331e1fde2798278f` | `7ea6dd59ea66fc3b4708c6b7ff8077f7a93c3ffcf060f3e1331e1fde2798278f` | `5902b57c3753e4b6dfd33f4961fb0e49620e4b546c33e0afc1a1b52086719318` |

For the revised J_0 checkers, the recorded outputs equal the accepted outputs after neutral label substitutions. The Appendix A checker retains its descriptive public filename because the manuscript points to it. Its output is the final Appendix A computation record.

## Pinned helpers and fixtures

The runner also pins the helper modules imported by the revised J_0 checkers and the two cited-text excerpts used by `paper_j1/deltaB_tables.py`; their public hashes are recorded in `verification/run.py` and the verification manifest.

| Public file | Public sha256 |
| --- | --- |
| `j0_three_c/eisplus_elliptic.py` | `837590e4382524131bdfc4b77dbdd462a1944deb746bb57c2af1eacb505ab7de` |
| `j0_three_c/refs/shared/check_cuspidal.py` | `494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76` |
| `j0_three_c/refs/shared/check_pointcounts.py` | `92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54` |
| `j0_three_d/eisplus_elliptic.py` | `aaa176098a635ee288848dc4df772609728adffe9b012f903500678eda136007` |
| `j0_three_d/lib/check_cuspidal.py` | `494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76` |
| `j0_three_d/lib/check_pointcounts.py` | `92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54` |
| `j0_two_prime_power/eisplus_elliptic.py` | `087c667cad386eeeb584a279edc5b8f7fed081b4b6822a9ee6138f36a68e0380` |
| `j0_two_prime_power/lib/check_cuspidal.py` | `494b0ffadcbc7e65a6f91cf06eb60efe6cca1eacbccc3d3e506452d5ad696a76` |
| `j0_two_prime_power/lib/check_pointcounts.py` | `92ce1a3ab5777be934f22b01bfd9a62522c8afd1858784f511fab29f40c96c54` |
| `paper_j1/yang2_excerpt.txt` | `b583ab453862bfc9d2ebcd778df6c52fd7ecacd4db4692d380832173617c639a` |
| `paper_j1/dehmz_excerpt.txt` | `05e29e42a0e5a9e15170a0c8eb237fe0f34dc9646e4c3a97372a35c1a6d0d6c8` |

The `[...]_SOURCE` labels name the public proof copies while retaining the source hash in the table; checker substitutions use public paths and names.

## Not included

The proof copies also cite checkers and exploration scripts for the ℓ ≥ 5 part, the first 3-primary family and some remarks; these are not included and are not used by `run.py`.

## Included checks

- The `J_0(N)` 3-primary checks cover the finite facts used for the two 3-primary proof branches and exact Eisenstein-kernel comparisons.
- The `J_0(N)` 2-primary checks cover odd prime powers, odd levels, levels twice an odd integer, and levels divisible by four.
- The `J_1(p)` checks cover the prime-level cuspidal lattice, finite group calculations, Hecke relations, prime-power pattern calculations, and the exact indices at `N = 25`, `49`, and `121`.
- The Appendix A checker independently recomputes the cusp-orbit data, divisor matrix, lattice ranks, determinants, invariant factors, class-number controls, and eta-unit checks used in the computation behind Proposition 14.9.
- The paper-level checks cover the revised text, cusp orbits, eta-unit identities, the order-two point at `X_1(49)`, negative controls, and the two delta audits.
- The Markdown math checker and its documented review-copy exemptions are recorded in `verification/reviews/README.md` under “Markdown math checker”.

## Public reviews

The kept public report copies are the paper reviews 27–34; reports 01–26 are represented by `verification/reviews/SOURCE_REVIEWS.md`. Local paths, workspace names, and process-only wording are removed; findings, verdicts, corrections, tests, and bound mathematical hashes are retained. The index is `verification/reviews/README.md`, and the source-review table gives the correction destinations.

## Checks of the merged paper

The folder `j1n/` contains the data file `cuspidal_N200.tsv`, the checkers `check_cuspidal_table.py` and `check_index_matrices.py`, and the certificate folder `level195/`, as shipped with the merged paper and copied unchanged (the check of one explicit cycle in `geometric.py` and the script `loop.py` were added afterwards), together with the recorded outputs of the two checkers. These checks are not run by `run.py`; the commands and the SHA-256 values of the recorded outputs are listed in `VERIFICATION.md`. The material above in this file concerns the earlier version (tag v1.0).
