# level2p

Computations for: Theorem 27.2 (the levels 2p).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `CHECKS` | `orbits.py 20000` | `CHECKS/outputs/orbits_20000.normal.out` | `CHECKS/outputs/orbits_20000.optimized.out` |
| `CHECKS` | `orbits.py planted` | `CHECKS/outputs/orbits_planted.normal.out` | `CHECKS/outputs/orbits_planted.optimized.out` |
| `CHECKS` | `orbits.py 7` | `CHECKS/outputs/orbits_bound.normal.out` | `CHECKS/outputs/orbits_bound.optimized.out` |
| `CHECKS` | `hyp2.py controls` | `CHECKS/outputs/hecke_controls.normal.out` | `CHECKS/outputs/hecke_controls.optimized.out` |
| `CHECKS` | `hyp2.py planted elliptic` | `CHECKS/outputs/hecke_planted_elliptic.normal.out` | `CHECKS/outputs/hecke_planted_elliptic.optimized.out` |
| `CHECKS` | `hyp2.py planted hecke` | `CHECKS/outputs/hecke_planted_hecke.normal.out` | `CHECKS/outputs/hecke_planted_hecke.optimized.out` |
| `CHECKS` | `hyp2.py planted square` | `CHECKS/outputs/hecke_planted_square.normal.out` | `CHECKS/outputs/hecke_planted_square.optimized.out` |
| `CHECKS` | `hyp2.py planted layer` | `CHECKS/outputs/hecke_planted_layer.normal.out` | `CHECKS/outputs/hecke_planted_layer.optimized.out` |
| `CHECKS` | `hyp2.py primes 7 23 31 47 71 79 103 127 151 167 191 199 223 239 263 271 311 359 367 383 431 439 463 479 487 503 599 607 631 647 719 727 743 751 823 839 863 887 911 919 967 983 991` | `CHECKS/outputs/hecke_below_1000.normal.out` | `CHECKS/outputs/hecke_below_1000.optimized.out` |
| `CHECKS` | `hyp2.py primes 1031 1039 1063 1087 1103 1151 1223 1231 1279 1303 1319 1327 1367 1399 1423 1439 1447 1471 1487 1511 1543 1559 1567 1583 1607 1663` | `CHECKS/outputs/hecke_1000_1700.normal.out` | `CHECKS/outputs/hecke_1000_1700.optimized.out` |
| `CHECKS` | `hyp2.py primes 1759 1783 1823 1831 1847 1871 1879 1951 1999 2039 2063 2087 2111 2143 2207 2239 2287 2311 2351 2383 2399 2423 2447 2503 2543 2551 2591` | `CHECKS/outputs/hecke_1700_2600.normal.out` | `CHECKS/outputs/hecke_1700_2600.optimized.out` |
