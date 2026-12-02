# seventeen_pairs

Computations for: Proposition 26.4 (the seventeen pairs) and the section on the pair (3,18).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/verify.py bounds` | `CHECKS/outputs/bounds.normal.out` | `CHECKS/outputs/bounds.optimized.out` |
| `.` | `CHECKS/verify.py push` | `CHECKS/outputs/push.normal.out` | `CHECKS/outputs/push.optimized.out` |
| `.` | `CHECKS/verify.py prime-to-three` | `CHECKS/outputs/prime-to-three.normal.out` | `CHECKS/outputs/prime-to-three.optimized.out` |
| `.` | `CHECKS/verify.py plane` | `CHECKS/outputs/plane.normal.out` | `CHECKS/outputs/plane.optimized.out` |
| `.` | `CHECKS/verify.py plane-labels` | `CHECKS/outputs/plane-labels.normal.out` | `CHECKS/outputs/plane-labels.optimized.out` |
| `.` | `CHECKS/verify.py split-sensitivity` | `CHECKS/outputs/split-sensitivity.normal.out` | `CHECKS/outputs/split-sensitivity.optimized.out` |
| `.` | `CHECKS/verify.py tate` | `CHECKS/outputs/tate.normal.out` | `CHECKS/outputs/tate.optimized.out` |
| `.` | `CHECKS/verify.py closed-point` | `CHECKS/outputs/closed-point.normal.out` | `CHECKS/outputs/closed-point.optimized.out` |
| `.` | `CHECKS/verify.py dictionary` | `CHECKS/outputs/dictionary.normal.out` | `CHECKS/outputs/dictionary.optimized.out` |
| `.` | `CHECKS/verify.py algebraic-tate` | `CHECKS/outputs/algebraic-tate.normal.out` | `CHECKS/outputs/algebraic-tate.optimized.out` |
| `.` | `CHECKS/verify.py printed-functions` | `CHECKS/outputs/printed-functions.normal.out` | `CHECKS/outputs/printed-functions.optimized.out` |
| `.` | `CHECKS/verify.py local-inputs` | `CHECKS/outputs/local-inputs.normal.out` | `CHECKS/outputs/local-inputs.optimized.out` |
| `.` | `CHECKS/verify.py local-without-periods` | `CHECKS/outputs/local-without-periods.normal.out` | `CHECKS/outputs/local-without-periods.optimized.out` |
| `.` | `CHECKS/verify.py alter-local-coordinate` | `CHECKS/outputs/alter-local-coordinate.normal.out` | `CHECKS/outputs/alter-local-coordinate.optimized.out` |
| `.` | `CHECKS/verify.py alter-row` | `CHECKS/outputs/alter-row.normal.out` | `CHECKS/outputs/alter-row.optimized.out` |
| `.` | `CHECKS/verify.py alter-hecke-prime` | `CHECKS/outputs/alter-hecke-prime.normal.out` | `CHECKS/outputs/alter-hecke-prime.optimized.out` |
| `.` | `CHECKS/verify.py alter-divisor` | `CHECKS/outputs/alter-divisor.normal.out` | `CHECKS/outputs/alter-divisor.optimized.out` |
| `.` | `CHECKS/verify.py alter-exponent` | `CHECKS/outputs/alter-exponent.normal.out` | `CHECKS/outputs/alter-exponent.optimized.out` |
| `.` | `CHECKS/verify.py alter-cusp-orbit` | `CHECKS/outputs/alter-cusp-orbit.normal.out` | `CHECKS/outputs/alter-cusp-orbit.optimized.out` |
| `.` | `CHECKS/verify.py alter-wild-image` | `CHECKS/outputs/alter-wild-image.normal.out` | `CHECKS/outputs/alter-wild-image.optimized.out` |

The files `STATEMENT.md`, `LEVEL_18.md` and `TATE.md` are read by programs of this folder: they hold the tables that the programs check. Where a letter or a name in them differs from the paper, the paper is the reference.
