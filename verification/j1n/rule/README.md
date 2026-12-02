# rule

Computations for: Theorem 22.1 (the rule); the least levels in Proposition 24.10.

Run each command from the working directory listed, with `python3 -I -B` and with `python3 -I -B -O`. It must exit with the status listed in `../COMMANDS.tsv` and, where a recorded output is listed, print exactly that file: on standard output, or, for a command that must refuse, on standard error (the column `stream` of `../COMMANDS.tsv` says which). Some commands of the larger folders run for several minutes.

| working directory | command | recorded output | recorded output, optimized mode |
|---|---|---|---|
| `.` | `CHECKS/verify.py --verify` | `CHECKS/expected.out` | `CHECKS/expected.out` |
| `.` | `CHECKS/verify.py --table --reference --limit 400` | `CHECKS/survey.tsv` | `CHECKS/survey.tsv` |
| `.` | `CHECKS/verify.py --pair 80 3 13 --reference` | none | none |
| `.` | `CHECKS/verify.py --pair 85 2` | none | none |
| `.` | `CHECKS/least_levels.py` | none | none |
| `.` | `CHECKS/least_levels.py --type 0 1 1` | none | none |
| `.` | `CHECKS/least_levels.py --type 2 1 1 --bound-only` | none | none |
| `.` | `CHECKS/verify.py --examples` | none | none |
| `.` | `CHECKS/verify.py --pair 883227 304 29407 42638` | none | none |
| `.` | `CHECKS/verify.py --pair 186337 10152 23635` | none | none |
| `.` | `CHECKS/verify.py --pair 252089569 1510139 1632054` | none | none |
| `.` | `CHECKS/independent/r25_signed.py --extras --external CHECKS/independent/r25_external_pairs.out` | none | none |
| `.` | `CHECKS/independent/r25_signed.py --controls` | none | none |
| `.` | `CHECKS/independent/r25_signed.py --minimum-twelve` | `CHECKS/independent/r25_min12.normal.out` | `CHECKS/independent/r25_min12.optimized.out` |
| `.` | `CHECKS/verify.py --pair 8 3 --reference --mutate carry` | none | none |
| `.` | `CHECKS/verify.py --pair 17 3 --reference --mutate no-elliptic` | none | none |
| `.` | `CHECKS/verify.py --pair 7 2 --reference --mutate no-elliptic` | none | none |
| `.` | `CHECKS/verify.py --pair 35 2 --reference --mutate skip-cubic-local` | none | none |
| `.` | `CHECKS/verify.py --pair 80 3 13 --reference --mutate skip-cusp` | none | none |
| `.` | `CHECKS/verify.py --controls` | none | none |
