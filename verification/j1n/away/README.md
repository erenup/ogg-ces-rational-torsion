# away

Computations for: Theorem 26.1; Proposition 27.1; the odd point counts of $J_1(22)$ and $J_1(26)$ at primes that split completely in $\mathbf{Q}(\zeta_{11})$ and $\mathbf{Q}(\zeta_{13})$ (`CHECKS/odd2p.py`).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/replay.py` | none | none |
| `CHECKS` | `replay.py` | none | none |
| `CHECKS` | `rows.py 25-5` | `CHECKS/output/25-5.normal.out` | `CHECKS/output/25-5.optimized.out` |
| `CHECKS` | `rows.py 25-5 smaller-field` | `CHECKS/output/25-5.smaller-field.normal.out` | `CHECKS/output/25-5.smaller-field.optimized.out` |
| `CHECKS` | `rows.py 46-23` | `CHECKS/output/46-23.normal.out` | `CHECKS/output/46-23.optimized.out` |
| `CHECKS` | `rows.py 46-23 first-place-only` | `CHECKS/output/46-23.first-place-only.normal.out` | `CHECKS/output/46-23.first-place-only.optimized.out` |
| `CHECKS` | `rows.py 35-5` | `CHECKS/output/35-5.normal.out` | `CHECKS/output/35-5.optimized.out` |
| `CHECKS` | `rows.py 35-5 erase-diamond` | `CHECKS/output/35-5.erase-diamond.normal.out` | `CHECKS/output/35-5.erase-diamond.optimized.out` |
| `CHECKS` | `rows.py 32-4` | `CHECKS/output/32-4.normal.out` | `CHECKS/output/32-4.optimized.out` |
| `CHECKS` | `rows.py 32-4 triple-orbits` | `CHECKS/output/32-4.triple-orbits.normal.out` | `CHECKS/output/32-4.triple-orbits.optimized.out` |
| `CHECKS` | `rows.py 15-5-5` | `CHECKS/output/15-5-5.normal.out` | `CHECKS/output/15-5-5.optimized.out` |
| `CHECKS` | `rows.py 15-5-5 nonunit-cover` | `CHECKS/output/15-5-5.nonunit-cover.normal.out` | `CHECKS/output/15-5-5.nonunit-cover.optimized.out` |
| `CHECKS` | `rows.py 15-15-3` | `CHECKS/output/15-15-3.normal.out` | `CHECKS/output/15-15-3.optimized.out` |
| `CHECKS` | `rows.py 15-15-3 split-only-at-mark` | `CHECKS/output/15-15-3.split-only-at-mark.normal.out` | `CHECKS/output/15-15-3.split-only-at-mark.optimized.out` |
| `CHECKS` | `degree_sanity.py` | `CHECKS/output/degree_sanity.normal.out` | `CHECKS/output/degree_sanity.optimized.out` |
| `CHECKS` | `degree_sanity.py unsigned` | `CHECKS/output/degree_sanity.unsigned.normal.out` | `CHECKS/output/degree_sanity.unsigned.optimized.out` |
| `CHECKS` | `obstructions.py` | `CHECKS/output/obstructions.normal.out` | `CHECKS/output/obstructions.optimized.out` |
| `CHECKS` | `obstructions.py force-untwisted` | `CHECKS/output/obstructions.force-untwisted.normal.out` | `CHECKS/output/obstructions.force-untwisted.optimized.out` |
| `CHECKS` | `excluded14.py` | `CHECKS/output/excluded14.normal.out` | `CHECKS/output/excluded14.optimized.out` |
| `CHECKS` | `excluded14.py wrong-point` | `CHECKS/output/excluded14.wrong-point.normal.out` | `CHECKS/output/excluded14.wrong-point.optimized.out` |
| `CHECKS` | `excluded14.py wrong-action` | `CHECKS/output/excluded14.wrong-action.normal.out` | `CHECKS/output/excluded14.wrong-action.optimized.out` |
| `CHECKS` | `excluded14.py omit-infinity` | `CHECKS/output/excluded14.omit-infinity.normal.out` | `CHECKS/output/excluded14.omit-infinity.optimized.out` |
| `.` | `CHECKS/excluded14.py` | `CHECKS/output/excluded14.normal.out` | `CHECKS/output/excluded14.optimized.out` |
| `CHECKS` | `odd2p.py` | `CHECKS/output/odd2p.normal.out` | `CHECKS/output/odd2p.optimized.out` |
| `CHECKS` | `odd2p.py level-14` | `CHECKS/output/odd2p.level-14.normal.out` | `CHECKS/output/odd2p.level-14.optimized.out` |
| `CHECKS` | `odd2p.py nonsplit-prime` | `CHECKS/output/odd2p.nonsplit-prime.normal.out` | `CHECKS/output/odd2p.nonsplit-prime.optimized.out` |
| `.` | `CHECKS/odd2p.py` | `CHECKS/output/odd2p.normal.out` | `CHECKS/output/odd2p.optimized.out` |
