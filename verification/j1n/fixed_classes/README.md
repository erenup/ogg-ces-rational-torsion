# fixed_classes

Computations for: Proposition 27.12 (fixed classes and stable divisors at the ninety-two pairs).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `CHECKS` | `hyp2.py controls` | `CHECKS/outputs/controls.normal.out` | `CHECKS/outputs/controls.optimized.out` |
| `CHECKS` | `hyp2.py primes 7 23 31 47 71 79 103 127 151 167 191 199 223 239 263 271 311 359 367 383 431 439 463 479 487 503 599 607 631 647 719 727 743 751 823 839 863 887 911 919 967 983 991` | `CHECKS/outputs/primes_below_1000.normal.out` | `CHECKS/outputs/primes_below_1000.optimized.out` |
| `CHECKS` | `hyp2.py planted elliptic` | `CHECKS/outputs/planted_elliptic.normal.out` | `CHECKS/outputs/planted_elliptic.optimized.out` |
| `CHECKS` | `hyp2.py planted hecke` | `CHECKS/outputs/planted_hecke.normal.out` | `CHECKS/outputs/planted_hecke.optimized.out` |
| `CHECKS` | `hyp2.py planted square` | `CHECKS/outputs/planted_square.normal.out` | `CHECKS/outputs/planted_square.optimized.out` |
| `CHECKS` | `hyp2.py planted layer` | `CHECKS/outputs/planted_layer.normal.out` | `CHECKS/outputs/planted_layer.optimized.out` |
| `CHECKS` | `table.py outputs/primes_below_1000.normal.out` | `CHECKS/outputs/table.normal.out` | `CHECKS/outputs/table.optimized.out` |
| `CHECKS` | `rows_all.py` | `CHECKS/outputs/rows.normal.out` | `CHECKS/outputs/rows.optimized.out` |
| `CHECKS` | `fixed_stable.py rows 5,1 5,5 6,1 6,2 6,3 6,6 7,1 7,7 8,1 8,2 8,4 8,8 9,1 9,3 9,9 10,1 10,2 10,5 10,10 11,1 11,11 12,1 12,2 12,3 12,4 12,6 12,12 13,1 13,13 14,1 14,2 14,7 14,14 15,1 15,3 15,5 15,15 16,1 16,2 16,4 16,8 16,16 17,1 17,17 18,1 18,2 18,3 18,6 18,9 18,18 19,1 19,19 20,1 20,2 20,4 20,5 20,10 20,20 21,1 21,3 21,7 21,21 22,1 22,2 22,11 22,22 24,1 24,2 24,3 24,4 24,6 24,8 24,12 24,24 26,1 26,2 26,13 26,26 28,1 28,2 28,4 28,7 28,14 28,28 30,1 30,2 30,3 30,5 30,6 30,10 30,15 30,30` | `CHECKS/outputs/map.normal.out` | `CHECKS/outputs/map.optimized.out` |
| `CHECKS` | `fixed_stable.py agree 13` | `CHECKS/outputs/agree_13.normal.out` | `CHECKS/outputs/agree_13.optimized.out` |
| `CHECKS` | `fixed_stable.py agree 28` | `CHECKS/outputs/agree_28.normal.out` | `CHECKS/outputs/agree_28.optimized.out` |
| `CHECKS` | `fixed_stable.py planted hecke` | `CHECKS/outputs/planted2_hecke.normal.out` | `CHECKS/outputs/planted2_hecke.optimized.out` |
| `CHECKS` | `fixed_stable.py planted small` | `CHECKS/outputs/planted2_small.normal.out` | `CHECKS/outputs/planted2_small.optimized.out` |
| `CHECKS` | `fixed_stable.py planted divisor` | `CHECKS/outputs/planted2_divisor.normal.out` | `CHECKS/outputs/planted2_divisor.optimized.out` |
| `CHECKS` | `fixed_stable.py planted galois` | `CHECKS/outputs/planted2_galois.normal.out` | `CHECKS/outputs/planted2_galois.optimized.out` |
| `CHECKS` | `fixed_stable.py witness 28 7 234 0 1 1 7` | `CHECKS/outputs/witness_28_234.normal.out` | `CHECKS/outputs/witness_28_234.optimized.out` |
| `CHECKS` | `fixed_stable.py witness 28 7 26 0 1 1 7` | `CHECKS/outputs/witness_28_26.normal.out` | `CHECKS/outputs/witness_28_26.optimized.out` |
