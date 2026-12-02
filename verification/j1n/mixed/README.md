# mixed

Computations for: The curves X_1(M,N) in their form over the rational field (Corollary 24.9).

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/verify.py` | `CHECKS/expected.out` | `CHECKS/expected.out` |
| `.` | `CHECKS/verify.py --pair 5 40` | none | none |
| `.` | `CHECKS/verify.py --orbit-pair 3 21` | none | none |
| `.` | `CHECKS/verify.py --pair 4 8 --mutate halve-even` | none | none |
| `.` | `CHECKS/verify.py --pair 5 40 --mutate unfold-square` | none | none |
| `.` | `CHECKS/verify.py --pair 4 28 --mutate unanchor` | none | none |
| `.` | `CHECKS/verify.py --pair 4 28 --mutate folded-unanchor` | none | none |
| `.` | `CHECKS/verify.py --pair 5 40 --mutate skip-eight` | none | none |
